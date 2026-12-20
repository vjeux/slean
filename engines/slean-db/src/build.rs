//! Building a database from the `.olean` files of an import closure.

use crate::dtree::{K_ARROW, K_CONST, K_FVAR, K_LIT, K_OTHER, K_PROJ, K_STAR, KeyRec, TrieBuilder};
use crate::error::{Error, Result};
use crate::format::{
    self, ConstRec, DefaultRec, InstRec, ModuleRec, NONE, SimpRec, SimpSetRec, flag, kind, sec,
    simp_flag, simp_kind, vis,
};
use crate::proof;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_olean::closure::{ClosureModule, ModName, SearchPath, imports_of, open_closure};
use slean_olean::decode::{ConstantInfo, DefinitionSafety, QuotKind, ReducibilityHints};
use slean_olean::ext::{Key, Literal, Origin, Scoped, SimpEntry};
use slean_olean::term::TermsSink;
use slean_olean::{ModuleData, Ptr};
use slean_term::{ExprId, NameId, Store, Terms, TermsMut};
use std::time::{Duration, Instant};

type CI = ConstantInfo<NameId, ExprId>;

/// What a build produced, for reports.
#[derive(Debug, Default)]
pub struct BuildStats {
    pub modules: usize,
    pub constants: usize,
    pub proofs: usize,
    pub proof_bytes: usize,
    /// The bytes the proof tier's sections take (compressed or not), wherever they go.
    pub proof_stored_bytes: usize,
    pub instances: usize,
    pub simp_sets: usize,
    pub simp_entries: usize,
    pub ext_entries: usize,
    pub term_bytes: usize,
    pub total_bytes: usize,
    pub open_closure: Duration,
    pub decode_interfaces: Duration,
    pub freeze: Duration,
    /// The store renumbered canonically and phase 1 run again against it.
    pub renumber: Duration,
    pub fingerprints: Duration,
    pub encode_proofs: Duration,
    pub assemble: Duration,
}

/// A scoped `SimpEntry` as a module's output keeps it: its record (set and module unset), its
/// keys and its extra names.
type SimpOut = (SimpRec, Vec<KeyRec>, Vec<u32>);

struct ModOut {
    name: NameId,
    is_module: bool,
    imports: Vec<(ModName, u8)>,
    /// Constant, the pointer of a theorem's value, visibility.
    consts: Vec<(CI, Option<Ptr>, u8)>,
    /// Instance entries: record (module unset), keys, synthOrder.
    insts: Vec<(InstRec, Vec<KeyRec>, Vec<u32>)>,
    /// Default instances (module unset).
    defaults: Vec<DefaultRec>,
    /// Extensions whose entries all decode as scoped `SimpEntry`s in this module, with the
    /// entries: record (set and module unset), keys, extra names.
    simps: Vec<(NameId, Vec<SimpOut>)>,
    /// Extensions with an entry that is not a `SimpEntry` in this module.
    not_simp: Vec<NameId>,
    /// Per extension with entries: the fingerprint of every entry.
    ext_fps: Vec<(NameId, Vec<crate::fp::Fp>)>,
}

fn simp_rec<T: TermsMut>(
    t: &mut T,
    index: usize,
    e: Scoped<NameId, SimpEntry<NameId, ExprId>>,
) -> Result<(SimpRec, Vec<KeyRec>, Vec<u32>)> {
    let (scoped, e) = match e {
        Scoped::Global(e) => (NONE, e),
        Scoped::Scoped(ns, e) => (ns.0, e),
    };
    let mut r = SimpRec {
        index: index as u32,
        scoped,
        ..SimpRec::default()
    };
    match e {
        SimpEntry::Thm(th) => {
            r.kind = simp_kind::THM;
            r.proof = th.proof.0;
            r.priority = small(th.priority, "simp priority")?;
            r.flags = (u8::from(th.post) * simp_flag::POST)
                | (u8::from(th.perm) * simp_flag::PERM)
                | (u8::from(th.rfl) * simp_flag::RFL)
                | (u8::from(th.backward_rfl) * simp_flag::BACKWARD_RFL);
            match th.origin {
                Origin::Decl { name, post, inv } => {
                    r.origin_kind = 0;
                    r.name = name.0;
                    r.flags |= (u8::from(post) * simp_flag::ORIGIN_POST)
                        | (u8::from(inv) * simp_flag::ORIGIN_INV);
                }
                Origin::FVar(n) => {
                    r.origin_kind = 1;
                    r.name = n.0;
                }
                Origin::Stx(..) => {
                    return Err(Error::Unsupported(
                        "a persisted simp theorem with a syntax origin".into(),
                    ));
                }
                Origin::Other(n) => {
                    r.origin_kind = 3;
                    r.name = n.0;
                }
            }
            let keys = th
                .keys
                .iter()
                .map(|k| key_rec(t, k))
                .collect::<Result<Vec<_>>>()?;
            Ok((r, keys, th.level_params.iter().map(|n| n.0).collect()))
        }
        SimpEntry::ToUnfold(n) => {
            r.kind = simp_kind::TO_UNFOLD;
            r.name = n.0;
            Ok((r, Vec::new(), Vec::new()))
        }
        SimpEntry::ToUnfoldThms(n, thms) => {
            r.kind = simp_kind::TO_UNFOLD_THMS;
            r.name = n.0;
            Ok((r, Vec::new(), thms.iter().map(|n| n.0).collect()))
        }
    }
}

/// The pointers of the entries of extension `ext` in the module's exported part, or `None` if
/// the module has a single part (whose entries are all exported).
fn exported_entries(m: &ClosureModule, ext: &str) -> Result<Option<FxHashSet<u64>>> {
    let img = &m.image;
    if img.parts().len() == 1 {
        return Ok(None);
    }
    let public = ModuleData::read(img, img.parts()[0].root()).map_err(|e| e.in_file(&m.path))?;
    let mut set = FxHashSet::default();
    if let Some(arr) = public.entries_of(img, ext)? {
        set.extend(img.array(arr)?.map(|p| p.0));
    }
    Ok(Some(set))
}

fn key_rec<T: TermsMut>(t: &mut T, k: &Key<NameId>) -> Result<KeyRec> {
    let mut r = KeyRec::default();
    match k {
        Key::Star => r.kind = K_STAR,
        Key::Other => r.kind = K_OTHER,
        Key::Arrow => r.kind = K_ARROW,
        Key::Lit(l) => {
            r.kind = K_LIT;
            match l {
                Literal::Nat(slean_olean::Nat::Small(n)) => {
                    r.lit = 0;
                    r.a = *n as u32;
                    r.b = (*n >> 32) as u32;
                }
                Literal::Nat(slean_olean::Nat::Big(limbs)) => {
                    r.lit = 1;
                    r.a = t.intern_big_nat(slean_term::nat_from_limbs(limbs)).0;
                }
                Literal::Str(s) => {
                    r.lit = 2;
                    r.a = t.intern_str(s).0;
                }
                Literal::ByteArray(b) => {
                    r.lit = 3;
                    r.a = t.intern_bytes(b).0;
                }
            }
        }
        Key::FVar(n, a) => {
            r.kind = K_FVAR;
            r.a = n.0;
            r.b = *a;
        }
        Key::Const(n, a) => {
            r.kind = K_CONST;
            r.a = n.0;
            r.b = *a;
        }
        Key::Proj(s, i, a) => {
            r.kind = K_PROJ;
            r.a = s.0;
            r.b = *i;
            r.c = *a;
        }
    }
    Ok(r)
}

fn small(v: u64, what: &str) -> Result<u32> {
    u32::try_from(v).map_err(|_| Error::Unsupported(format!("{what} {v} exceeds 32 bits")))
}

/// Where a build puts the proofs (spec 017 FR37).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ProofsMode {
    /// In the database file.
    #[default]
    Inline,
    /// In a companion file ([`Built::proofs`]), which [`crate::Db::attach_proofs`] attaches.
    Companion,
    /// Nowhere: an interface-only database.
    Omit,
}

/// How to build a database.
#[derive(Clone, Copy, Debug, Default)]
pub struct BuildOptions {
    pub proofs: ProofsMode,
    /// Carry the closure's value store (spec 017 FR41): every module part, so that the database
    /// can stand in for the module files.
    pub values: bool,
    /// Compress the proofs in zstd blocks of at least this many bytes (0: uncompressed; see
    /// [`crate::proofs::DEFAULT_BLOCK`]).
    pub block_size: usize,
}

/// What [`build_with`] wrote: the database file, and its companion proofs file.
pub struct Built {
    pub main: Vec<u8>,
    pub proofs: Option<Vec<u8>>,
    pub stats: BuildStats,
}

/// Build a database for the closure of `roots`, proofs inline and uncompressed. Returns the
/// file's bytes.
pub fn build(search: &SearchPath, roots: &[ModName]) -> Result<(Vec<u8>, BuildStats)> {
    let b = build_with(search, roots, BuildOptions::default())?;
    Ok((b.main, b.stats))
}

/// Build a database for the closure of `roots`.
pub fn build_with(search: &SearchPath, roots: &[ModName], opts: BuildOptions) -> Result<Built> {
    let mut stats = BuildStats::default();
    let t = Instant::now();
    let closure = open_closure(search, roots)?;
    stats.open_closure = t.elapsed();
    stats.modules = closure.len();
    let (lean_version, githash) = closure
        .first()
        .map(|m| {
            let h = m.image.parts()[0].header();
            (h.lean_version.clone(), h.githash.clone())
        })
        .unwrap_or_default();

    // Phase 1: every module's interface terms into one shared store (the records made here are
    // made again below, against the renumbered store).
    let t = Instant::now();
    let store = Store::new();
    let first: Vec<ModOut> = closure
        .par_iter()
        .map_init(|| store.builder(), decode_module)
        .collect::<Result<_>>()?;
    drop(first);
    stats.decode_interfaces = t.elapsed();

    let t = Instant::now();
    let frozen = store.freeze();
    stats.freeze = t.elapsed();

    // Reproducible databases: the builders above handed out term ids in blocks, in the order their
    // threads ran, so the store is renumbered in an order that depends only on its contents
    // (slean-term's canonical order, through its compact form), and phase 1 runs again against
    // it (every term found, none added), so that the records hold the canonical ids.
    let t = Instant::now();
    let frozen = {
        let order =
            frozen.canonical_order_by(|ids, cmp| ids.par_sort_unstable_by(|a, b| cmp(a, b)));
        let bytes =
            slean_term::compact_to_bytes(&frozen.to_compact_in(&order)).map_err(Error::Corrupt)?;
        drop(frozen);
        slean_term::Frozen::open_mapped(std::sync::Arc::new(bytes)).map_err(Error::Corrupt)?
    };
    let outs: Vec<ModOut> = closure
        .par_iter()
        .map_init(
            || frozen.local(),
            |local, m| -> Result<ModOut> {
                let out = decode_module(&mut *local, m)?;
                if !local.is_empty() {
                    return Err(Error::Corrupt(format!(
                        "{}: a term missing from the renumbered store",
                        m.path.display()
                    )));
                }
                Ok(out)
            },
        )
        .collect::<Result<_>>()?;
    stats.renumber = t.elapsed();

    let t = Instant::now();
    let fps = crate::fp::OwnedFpTables::build(&frozen);
    stats.fingerprints = t.elapsed();

    // Phase 2: proofs, each decoded into a worker's overlay on the frozen store and encoded as
    // the objects it adds.
    let t = Instant::now();
    let blobs: Vec<Vec<(Vec<u8>, crate::fp::Fp)>> = closure
        .par_iter()
        .zip(&outs)
        .map_init(
            || {
                (
                    frozen.local(),
                    crate::fp::Fingerprinter::new(Some(fps.view())),
                )
            },
            |(local, fper), (m, out)| -> Result<Vec<(Vec<u8>, crate::fp::Fp)>> {
                let mut v = Vec::new();
                for (_, proof, _) in &out.consts {
                    let Some(p) = proof else { continue };
                    let root = {
                        let mut sink = TermsSink(&mut *local);
                        let mut dec = slean_olean::decode::Decoder::new(&m.image, &mut sink);
                        dec.expr(*p).map_err(|e| e.in_file(&m.path))?
                    };
                    let fp = fper.expr(&*local, root);
                    v.push((proof::encode(&*local, root), fp));
                    fper.clear();
                    local.clear();
                }
                Ok(v)
            },
        )
        .collect::<Result<_>>()?;
    stats.encode_proofs = t.elapsed();

    // Phase 3: records and sections.
    let t = Instant::now();
    let module_index: FxHashMap<&ModName, u32> = closure
        .iter()
        .enumerate()
        .map(|(i, m)| (&m.name, i as u32))
        .collect();
    let mut modules = Vec::with_capacity(outs.len());
    let mut imports: Vec<u8> = Vec::new();
    let mut consts: Vec<ConstRec> = Vec::new();
    let mut extra: Vec<u32> = Vec::new();
    let mut proof_offsets: Vec<u64> = vec![0];
    let mut proofs: Vec<u8> = Vec::new();
    let mut nproofs = 0u32;
    let mut const_fps: Vec<u8> = Vec::new();
    let counts = frozen.counts();
    let mut name_first = vec![0u32; counts.names as usize];
    let mut name_last = vec![NONE; counts.names as usize];
    for (mi, (out, mod_blobs)) in outs.iter().zip(&blobs).enumerate() {
        let imports_off = (imports.len() / 8) as u32;
        for (n, f) in &out.imports {
            let idx = *module_index.get(n).ok_or_else(|| {
                Error::Corrupt(format!(
                    "import {} is not in the closure",
                    slean_olean::closure::mod_name_string(n)
                ))
            })?;
            format::put_u32(&mut imports, idx);
            format::put_u32(&mut imports, u32::from(*f));
        }
        let consts_off = consts.len() as u32;
        let mut blob_iter = mod_blobs.iter();
        for (ci, proof, v) in &out.consts {
            let mut proof_fp = None;
            let value = if proof.is_some() {
                let (blob, pf) = blob_iter.next().expect("one blob per proof");
                proof_fp = Some(*pf);
                proofs.extend_from_slice(blob);
                proof_offsets.push(proofs.len() as u64);
                nproofs += 1;
                nproofs - 1
            } else {
                ci.value().map_or(NONE, |e| e.0)
            };
            let rec = encode_const(ci, mi as u32, value, *v, &mut extra)?;
            let (iface, body) = crate::fp::constant_fps(
                ci,
                |n| fps.names[n.0 as usize],
                |e| fps.exprs[e.0 as usize],
                proof_fp,
            );
            const_fps.extend_from_slice(&iface.to_le_bytes());
            const_fps.extend_from_slice(&body.to_le_bytes());
            let idx = consts.len() as u32;
            let n = rec.name as usize;
            if name_first[n] == 0 {
                name_first[n] = idx + 1;
            } else {
                consts[name_last[n] as usize].next = idx;
            }
            name_last[n] = idx;
            consts.push(rec);
        }
        modules.push(ModuleRec {
            name: out.name.0,
            imports_off,
            imports_len: out.imports.len() as u32,
            consts_off,
            consts_len: consts.len() as u32 - consts_off,
            flags: u32::from(out.is_module),
        });
    }
    let mut roots_sec = Vec::new();
    for r in roots {
        format::put_u32(&mut roots_sec, module_index[r]);
    }
    // Instances: records in module order, the trie of the global ones, default instances.
    let mut inst_recs: Vec<InstRec> = Vec::new();
    let mut inst_keys: Vec<KeyRec> = Vec::new();
    let mut inst_synth: Vec<u32> = Vec::new();
    let mut defaults: Vec<DefaultRec> = Vec::new();
    let mut trie = TrieBuilder::default();
    for (mi, out) in outs.iter().enumerate() {
        for (rec, keys, synth) in &out.insts {
            let id = inst_recs.len() as u32;
            let mut r = *rec;
            r.module = mi as u32;
            r.keys = inst_keys.len() as u32;
            r.nkeys = keys.len() as u32;
            r.synth = inst_synth.len() as u32;
            r.nsynth = synth.len() as u32;
            inst_keys.extend_from_slice(keys);
            inst_synth.extend_from_slice(synth);
            if r.scoped == NONE {
                trie.insert(keys, id);
            }
            inst_recs.push(r);
        }
        for d in &out.defaults {
            defaults.push(DefaultRec {
                module: mi as u32,
                ..*d
            });
        }
    }
    let inst_trie = trie.finish(&frozen, |v| inst_recs[v as usize].module);
    stats.instances = inst_recs.len();

    // Simp sets: extensions all of whose entries are simp entries, with at least one theorem;
    // sorted by name for a deterministic layout.
    let not_simp: FxHashSet<NameId> = outs
        .iter()
        .flat_map(|o| o.not_simp.iter().copied())
        .collect();
    let mut set_names: Vec<NameId> = outs
        .iter()
        .flat_map(|o| o.simps.iter())
        .filter(|(n, recs)| {
            !not_simp.contains(n) && recs.iter().any(|r| r.0.kind == simp_kind::THM)
        })
        .map(|(n, _)| *n)
        .collect();
    set_names.sort_by_key(|n| frozen.name_to_string(*n));
    set_names.dedup();
    let mut simp_sets: Vec<SimpSetRec> = Vec::new();
    let mut simp_recs: Vec<SimpRec> = Vec::new();
    let mut simp_keys: Vec<KeyRec> = Vec::new();
    let mut simp_extra: Vec<u32> = Vec::new();
    let mut simp_tries = crate::dtree::TrieArrays::empty();
    for (si, &set) in set_names.iter().enumerate() {
        let first = simp_recs.len() as u32;
        let mut pre = TrieBuilder::default();
        let mut post = TrieBuilder::default();
        for (mi, out) in outs.iter().enumerate() {
            for (n, recs) in &out.simps {
                if *n != set {
                    continue;
                }
                for (rec, keys, extra) in recs {
                    let id = simp_recs.len() as u32;
                    let mut r = *rec;
                    r.set = si as u32;
                    r.module = mi as u32;
                    r.keys = simp_keys.len() as u32;
                    r.nkeys = keys.len() as u32;
                    r.extra = simp_extra.len() as u32;
                    r.nextra = extra.len() as u32;
                    simp_keys.extend_from_slice(keys);
                    simp_extra.extend_from_slice(extra);
                    if r.kind == simp_kind::THM && r.scoped == NONE {
                        if keys.is_empty() {
                            return Err(Error::Corrupt("simp theorem without keys".into()));
                        }
                        if r.flags & simp_flag::POST != 0 {
                            post.insert(keys, id);
                        } else {
                            pre.insert(keys, id);
                        }
                    }
                    simp_recs.push(r);
                }
            }
        }
        let module_of = |v: u32| simp_recs[v as usize].module;
        let (pre_roots, npre) = simp_tries.append(pre.finish(&frozen, module_of));
        let (post_roots, npost) = simp_tries.append(post.finish(&frozen, module_of));
        simp_sets.push(SimpSetRec {
            name: set.0,
            first,
            count: simp_recs.len() as u32 - first,
            pre_roots,
            npre,
            post_roots,
            npost,
            _pad: 0,
        });
    }
    stats.simp_sets = simp_sets.len();
    stats.simp_entries = simp_recs.len();

    // Extension entry fingerprints: every array's hash over all its entries, and the entries'
    // own fingerprints for the extensions the indexes are built from (instances, simp sets: their
    // Merkle trees' values), not for every extension (spec 017 FR33).
    let indexed: FxHashSet<NameId> = {
        let mut s: FxHashSet<NameId> = simp_sets.iter().map(|x| NameId(x.name)).collect();
        for out in &outs {
            for (n, _) in &out.ext_fps {
                if !s.contains(n) && frozen.name_to_string(*n) == "Lean.Meta.instanceExtension" {
                    s.insert(*n);
                }
            }
        }
        s
    };
    let mut ext_names: Vec<u32> = Vec::new();
    let mut ext_index: FxHashMap<NameId, u32> = FxHashMap::default();
    let mut ext_mods: Vec<u32> = Vec::new();
    let mut ext_arrays: Vec<format::ExtArrayRec> = Vec::new();
    let mut ext_fps: Vec<crate::fp::Fp> = Vec::new();
    for (mi, out) in outs.iter().enumerate() {
        let first = ext_arrays.len() as u32;
        for (n, efps) in &out.ext_fps {
            let ei = *ext_index.entry(*n).or_insert_with(|| {
                ext_names.push(n.0);
                (ext_names.len() - 1) as u32
            });
            let stored = indexed.contains(n);
            ext_arrays.push(format::ExtArrayRec {
                module: mi as u32,
                ext: ei,
                first: if stored { ext_fps.len() as u32 } else { NONE },
                count: efps.len() as u32,
                hash: crate::fp::ext_entries_fp(fps.names[n.0 as usize], efps),
            });
            if stored {
                ext_fps.extend_from_slice(efps);
            }
        }
        ext_mods.push(first);
        ext_mods.push(ext_arrays.len() as u32 - first);
    }
    stats.ext_entries = ext_fps.len();
    let terms = frozen.to_bytes();
    stats.term_bytes = terms.len();
    stats.constants = consts.len();
    stats.proofs = nproofs as usize;
    stats.proof_bytes = proofs.len();
    let mut extra_bytes = Vec::with_capacity(extra.len() * 4);
    for x in extra {
        format::put_u32(&mut extra_bytes, x);
    }
    let mut name_first_bytes = Vec::with_capacity(name_first.len() * 4);
    for x in name_first {
        format::put_u32(&mut name_first_bytes, x);
    }
    let modules_bytes = format::records_bytes(&modules);
    let consts_bytes = format::records_bytes(&consts);
    // The proof tier (spec 017 FR37): its sections, then where they go.
    let interface_id =
        crate::proofs::interface_id(terms.len(), &modules_bytes, &consts_bytes, &extra_bytes);
    let tier = crate::proofs::sections(proofs, &proof_offsets, opts.block_size);
    let mut meta = tier.meta;
    meta.interface_id = interface_id;
    meta.kind = match opts.proofs {
        ProofsMode::Inline => crate::proofs::kind::INLINE,
        ProofsMode::Companion => crate::proofs::kind::COMPANION,
        ProofsMode::Omit => crate::proofs::kind::OMITTED,
    };
    stats.proof_stored_bytes = tier.offsets.len() + tier.blocks.len() + tier.data.len();
    let tier_sections = tier.into_list(meta);
    let mut sections: Vec<(u32, Vec<u8>)> = vec![
        (sec::TERMS, terms),
        (sec::MODULES, modules_bytes),
        (sec::IMPORTS, imports),
        (sec::CONSTS, consts_bytes),
        (sec::EXTRA, extra_bytes),
        (sec::NAME_FIRST, name_first_bytes),
        (sec::ROOTS, roots_sec),
        (sec::INST_ENTRIES, format::records_bytes(&inst_recs)),
        (sec::INST_KEYS, format::records_bytes(&inst_keys)),
        (sec::INST_SYNTH, format::records_bytes(&inst_synth)),
        (sec::INST_NODES, format::records_bytes(&inst_trie.nodes)),
        (
            sec::INST_CHILDREN,
            format::records_bytes(&inst_trie.children),
        ),
        (sec::INST_VALUES, format::records_bytes(&inst_trie.values)),
        (sec::INST_MODS, format::records_bytes(&inst_trie.mods)),
        (sec::INST_ROOTS, format::records_bytes(&inst_trie.roots)),
        (sec::INST_DEFAULTS, format::records_bytes(&defaults)),
        (sec::SIMP_SETS, format::records_bytes(&simp_sets)),
        (sec::SIMP_ENTRIES, format::records_bytes(&simp_recs)),
        (sec::SIMP_KEYS, format::records_bytes(&simp_keys)),
        (sec::SIMP_EXTRA, format::records_bytes(&simp_extra)),
        (sec::SIMP_NODES, format::records_bytes(&simp_tries.nodes)),
        (
            sec::SIMP_CHILDREN,
            format::records_bytes(&simp_tries.children),
        ),
        (sec::SIMP_VALUES, format::records_bytes(&simp_tries.values)),
        (sec::SIMP_MODS, format::records_bytes(&simp_tries.mods)),
        (sec::SIMP_ROOTS, format::records_bytes(&simp_tries.roots)),
        (sec::FP_NAMES, format::records_bytes(&fps.names)),
        (sec::FP_CONSTS, const_fps),
        (sec::FP_META, crate::fp::FP_VERSION.to_le_bytes().to_vec()),
        (sec::EXT_NAMES, format::records_bytes(&ext_names)),
        (sec::EXT_MODS, format::records_bytes(&ext_mods)),
        (sec::EXT_ARRAYS, format::records_bytes(&ext_arrays)),
        (sec::EXT_FPS, format::records_bytes(&ext_fps)),
    ];
    if opts.values {
        sections.extend(crate::values::encode(&closure)?.into_sections());
    }
    let companion = match opts.proofs {
        ProofsMode::Inline => {
            sections.extend(tier_sections);
            None
        }
        ProofsMode::Companion => {
            sections.push((sec::PROOF_META, format::records_bytes(&[meta])));
            Some(format::assemble(&lean_version, &githash, &tier_sections))
        }
        ProofsMode::Omit => {
            sections.push((sec::PROOF_META, format::records_bytes(&[meta])));
            None
        }
    };
    let file = format::assemble(&lean_version, &githash, &sections);
    stats.assemble = t.elapsed();
    stats.total_bytes = file.len();
    Ok(Built {
        main: file,
        proofs: companion,
        stats,
    })
}

/// The proof tier's section ids (`PROOF_META` and the sections it locates).
const PROOF_SECTIONS: [u32; 5] = [
    sec::PROOF_META,
    sec::PROOF_OFFSETS,
    sec::PROOFS,
    sec::PROOF_BLOCKS,
    sec::PROOFS_Z,
];

/// The same database with its proofs laid out as `opts` says (spec 017 FR37): inline, in a
/// companion file or left out, plain or in zstd blocks. Every other section is copied unchanged,
/// so the result resolves every module, constant, extension entry and index as `db` does, and
/// a companion file it writes attaches to it. `db` needs its proofs (inline or attached) unless
/// they are left out.
pub fn relayout(db: &crate::Db, opts: BuildOptions) -> Result<Built> {
    let t = Instant::now();
    let mut stats = BuildStats::default();
    // (id, codec, bytes as stored): every section but the proof tier's, copied as it is stored.
    let mut sections: Vec<(u32, u32, Vec<u8>)> = db
        .sections()
        .iter()
        .filter(|(id, _)| !PROOF_SECTIONS.contains(id))
        .filter_map(|(id, _)| db.stored_section(*id).map(|(c, b)| (*id, c, b.to_vec())))
        .collect();
    let old = db.proof_meta;
    let mut meta = crate::proofs::ProofMetaRec {
        count: old.count,
        interface_id: old.interface_id,
        ..Default::default()
    };
    let tier = if opts.proofs == ProofsMode::Omit {
        None
    } else {
        let mut stream = Vec::new();
        let mut offsets = Vec::with_capacity(old.count as usize + 1);
        offsets.push(0u64);
        for i in 0..old.count {
            stream.extend_from_slice(&db.proof_blob(i)?);
            offsets.push(stream.len() as u64);
        }
        stats.proof_bytes = stream.len();
        let tier = crate::proofs::sections(stream, &offsets, opts.block_size);
        meta.compressed = tier.meta.compressed;
        meta.proofs_id = tier.meta.proofs_id;
        stats.proof_stored_bytes = tier.offsets.len() + tier.blocks.len() + tier.data.len();
        Some(tier)
    };
    meta.kind = match opts.proofs {
        ProofsMode::Inline => crate::proofs::kind::INLINE,
        ProofsMode::Companion => crate::proofs::kind::COMPANION,
        ProofsMode::Omit => crate::proofs::kind::OMITTED,
    };
    let mut companion = None;
    let raw = format::codec::RAW;
    match (opts.proofs, tier) {
        (ProofsMode::Inline, Some(tier)) => {
            sections.extend(tier.into_list(meta).into_iter().map(|(id, b)| (id, raw, b)))
        }
        (ProofsMode::Companion, Some(tier)) => {
            sections.push((sec::PROOF_META, raw, format::records_bytes(&[meta])));
            companion = Some(format::assemble(
                &db.lean_version,
                &db.githash,
                &tier.into_list(meta),
            ));
        }
        _ => sections.push((sec::PROOF_META, raw, format::records_bytes(&[meta]))),
    }
    let stored: Vec<(u32, u32, &[u8])> =
        sections.iter().map(|(i, c, b)| (*i, *c, &b[..])).collect();
    let main = format::assemble_coded(&db.lean_version, &db.githash, &stored);
    stats.modules = db.modules().len();
    stats.constants = db.consts().len();
    stats.proofs = old.count as usize;
    stats.total_bytes = main.len();
    stats.assemble = t.elapsed();
    Ok(Built {
        main,
        proofs: companion,
        stats,
    })
}

fn names(out: &mut Vec<u32>, ns: &[NameId]) {
    out.push(ns.len() as u32);
    out.extend(ns.iter().map(|n| n.0));
}

fn encode_const(ci: &CI, module: u32, value: u32, v: u8, extra: &mut Vec<u32>) -> Result<ConstRec> {
    let cv = ci.cv();
    let mut rec = ConstRec {
        name: cv.name.0,
        module,
        ty: cv.ty.0,
        value,
        extra: u32::try_from(extra.len())
            .map_err(|_| Error::Unsupported("constant data exceeds 4G entries".into()))?,
        next: NONE,
        hints: 0,
        kind: 0,
        flags: 0,
        misc: 0,
        vis: v,
    };
    names(extra, &cv.level_params);
    match ci {
        ConstantInfo::Axiom { is_unsafe, .. } => {
            rec.kind = kind::AXIOM;
            rec.flags = if *is_unsafe { flag::UNSAFE } else { 0 };
        }
        ConstantInfo::Defn {
            hints, safety, all, ..
        } => {
            rec.kind = kind::DEFN;
            let s = match safety {
                DefinitionSafety::Unsafe => 0,
                DefinitionSafety::Safe => 1,
                DefinitionSafety::Partial => 2,
            };
            let h = match hints {
                ReducibilityHints::Opaque => 0,
                ReducibilityHints::Abbrev => 1,
                ReducibilityHints::Regular(x) => {
                    rec.hints = *x;
                    2
                }
            };
            rec.misc = s | h << 2;
            names(extra, all);
        }
        ConstantInfo::Thm { all, .. } => {
            rec.kind = kind::THM;
            names(extra, all);
        }
        ConstantInfo::Opaque { is_unsafe, all, .. } => {
            rec.kind = kind::OPAQUE;
            rec.flags = if *is_unsafe { flag::UNSAFE } else { 0 };
            names(extra, all);
        }
        ConstantInfo::Quot { kind: k, .. } => {
            rec.kind = kind::QUOT;
            rec.misc = match k {
                QuotKind::Type => 0,
                QuotKind::Ctor => 1,
                QuotKind::Lift => 2,
                QuotKind::Ind => 3,
            };
        }
        ConstantInfo::Induct {
            num_params,
            num_indices,
            all,
            ctors,
            num_nested,
            is_rec,
            is_unsafe,
            is_impredicative,
            is_k,
            has_projections,
            has_eta,
            has_large_elim,
            ..
        } => {
            rec.kind = kind::INDUCT;
            rec.flags = (u8::from(*is_unsafe) * flag::UNSAFE)
                | (u8::from(*is_rec) * flag::IS_REC)
                | (u8::from(*is_impredicative) * flag::IS_IMPREDICATIVE)
                | (u8::from(*is_k) * flag::IS_K)
                | (u8::from(*has_projections) * flag::HAS_PROJECTIONS)
                | (u8::from(*has_eta) * flag::HAS_ETA)
                | (u8::from(*has_large_elim) * flag::HAS_LARGE_ELIM);
            extra.push(small(*num_params, "numParams")?);
            extra.push(small(*num_indices, "numIndices")?);
            names(extra, all);
            names(extra, ctors);
            extra.push(small(*num_nested, "numNested")?);
        }
        ConstantInfo::Ctor {
            induct,
            cidx,
            num_params,
            num_fields,
            is_unsafe,
            ..
        } => {
            rec.kind = kind::CTOR;
            rec.flags = u8::from(*is_unsafe) * flag::UNSAFE;
            extra.push(induct.0);
            extra.push(small(*cidx, "cidx")?);
            extra.push(small(*num_params, "numParams")?);
            extra.push(small(*num_fields, "numFields")?);
        }
        ConstantInfo::Rec {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
            is_unsafe,
            ..
        } => {
            rec.kind = kind::REC;
            rec.flags = (u8::from(*is_unsafe) * flag::UNSAFE) | (u8::from(*k) * flag::K);
            names(extra, all);
            extra.push(small(*num_params, "numParams")?);
            extra.push(small(*num_indices, "numIndices")?);
            extra.push(small(*num_motives, "numMotives")?);
            extra.push(small(*num_minors, "numMinors")?);
            extra.push(rules.len() as u32);
            for r in rules {
                extra.push(r.ctor.0);
                extra.push(small(r.nfields, "nfields")?);
                extra.push(r.rhs.0);
            }
        }
    }
    Ok(rec)
}

/// Phase 1 of [`build_with`] for one module: its constants, instance and simp entries and extension
/// fingerprints, their terms interned through `b`.
fn decode_module<T: TermsMut>(b: &mut T, m: &ClosureModule) -> Result<ModOut> {
    let img = &m.image;
    let mut sink = TermsSink(b);
    let mut dec = slean_olean::decode::Decoder::new(img, &mut sink);
    let mut consts = Vec::with_capacity(m.data.constants.len());
    let mut index: FxHashMap<u64, usize> = FxHashMap::default();
    let single = img.parts().len() == 1;
    for &c in &m.data.constants {
        let (ci, proof) = dec
            .constant_opts(c, false)
            .map_err(|e| e.in_file(&m.path))?;
        let v = if single {
            vis::PRIVATE | vis::EXPORTED
        } else {
            vis::PRIVATE
        };
        index.insert(c.0, consts.len());
        consts.push((ci, proof, v));
    }
    if !single {
        let public =
            ModuleData::read(img, img.parts()[0].root()).map_err(|e| e.in_file(&m.path))?;
        for &c in &public.constants {
            match index.get(&c.0) {
                Some(&i) => consts[i].2 |= vis::EXPORTED,
                None => {
                    let (ci, proof) = dec
                        .constant_opts(c, false)
                        .map_err(|e| e.in_file(&m.path))?;
                    consts.push((ci, proof, vis::EXPORTED));
                }
            }
        }
    }
    // Instances and default instances (the private part's entries, a superset).
    let mut insts = Vec::new();
    if let Some(arr) = m.data.entries_of(img, "Lean.Meta.instanceExtension")? {
        let exported = exported_entries(m, "Lean.Meta.instanceExtension")?;
        let items: Vec<Ptr> = img.array(arr)?.collect();
        for (i, p) in items.into_iter().enumerate() {
            let e = dec
                .scoped_entry(p, |d, x| d.instance_entry(x))
                .map_err(|e| e.in_file(&m.path))?;
            let (scoped, ie) = match e {
                Scoped::Global(ie) => (NONE, ie),
                Scoped::Scoped(ns, ie) => (ns.0, ie),
            };
            if ie.keys.is_empty() {
                return Err(Error::Corrupt(format!(
                    "{}: instance entry without keys",
                    m.path.display()
                )));
            }
            let keys = ie
                .keys
                .iter()
                .map(|k| key_rec(&mut *dec.sink.0, k))
                .collect::<Result<Vec<_>>>()?;
            let synth = ie
                .synth_order
                .iter()
                .map(|&x| small(x, "synthOrder"))
                .collect::<Result<Vec<_>>>()?;
            let v = match &exported {
                None => vis::PRIVATE | vis::EXPORTED,
                Some(s) if s.contains(&p.0) => vis::PRIVATE | vis::EXPORTED,
                Some(_) => vis::PRIVATE,
            };
            let rec = InstRec {
                index: i as u32,
                val: ie.val.0,
                priority: small(ie.priority, "instance priority")?,
                global_name: ie.global_name.map_or(NONE, |n| n.0),
                scoped,
                attr_kind: ie.attr_kind,
                vis: v,
                ..InstRec::default()
            };
            insts.push((rec, keys, synth));
        }
    }
    let mut defaults = Vec::new();
    if let Some(arr) = m
        .data
        .entries_of(img, "Lean.Meta.defaultInstanceExtension")?
    {
        let exported = exported_entries(m, "Lean.Meta.defaultInstanceExtension")?;
        let items: Vec<Ptr> = img.array(arr)?.collect();
        for (i, p) in items.into_iter().enumerate() {
            let e = dec
                .default_instance_entry(p)
                .map_err(|e| e.in_file(&m.path))?;
            let v = match &exported {
                None => vis::PRIVATE | vis::EXPORTED,
                Some(s) if s.contains(&p.0) => vis::PRIVATE | vis::EXPORTED,
                Some(_) => vis::PRIVATE,
            };
            defaults.push(DefaultRec {
                module: 0,
                index: i as u32,
                class_name: e.class_name.0,
                instance_name: e.instance_name.0,
                priority: small(e.priority, "default instance priority")?,
                vis: u32::from(v),
            });
        }
    }
    // Simp sets: extensions whose entries all decode as scoped `SimpEntry`s (kept only if
    // they do in every module, decided after this pass).
    let mut simps = Vec::new();
    let mut not_simp = Vec::new();
    for &(ename, arr) in &m.data.entries {
        if img.name_is(ename, "Lean.Meta.instanceExtension")?
            || img.name_is(ename, "Lean.Meta.defaultInstanceExtension")?
        {
            continue;
        }
        let ext = dec.name(ename)?;
        let items: Vec<Ptr> = img.array(arr)?.collect();
        let mut decoded = Vec::with_capacity(items.len());
        for (i, p) in items.into_iter().enumerate() {
            match dec.scoped_entry(p, |d, x| d.simp_entry(x)) {
                Ok(e) => decoded.push((i, e)),
                Err(_) => break,
            }
        }
        if decoded.len() == img.obj(arr)?.array_len()? {
            let recs = decoded
                .into_iter()
                .map(|(i, e)| simp_rec(&mut *dec.sink.0, i, e))
                .collect::<Result<Vec<_>>>()
                .map_err(|e| Error::Corrupt(format!("{}: {e}", m.path.display())))?;
            simps.push((ext, recs));
        } else {
            not_simp.push(ext);
        }
    }
    // Fingerprints of every entry of every extension.
    let mut ext_fps = Vec::new();
    let mut memo = FxHashMap::default();
    for &(ename, arr) in &m.data.entries {
        let ext = dec.name(ename)?;
        let fps = img
            .array(arr)?
            .map(|p| crate::fp::object_fp(img, p, &mut memo))
            .collect::<Result<Vec<_>>>()
            .map_err(|e| Error::Corrupt(format!("{}: {e}", m.path.display())))?;
        ext_fps.push((ext, fps));
    }
    drop(dec);
    let mut name = NameId::ANONYMOUS;
    for c in &m.name {
        name = b.mk_name_str(name, c);
    }
    let imports = imports_of(img, &m.data)?
        .into_iter()
        .zip(&m.data.imports)
        .map(|(n, i)| {
            let f =
                u8::from(i.import_all) | u8::from(i.is_exported) << 1 | u8::from(i.is_meta) << 2;
            (n, f)
        })
        .collect();
    Ok(ModOut {
        name,
        is_module: m.data.is_module,
        imports,
        consts,
        insts,
        defaults,
        simps,
        not_simp,
        ext_fps,
    })
}
