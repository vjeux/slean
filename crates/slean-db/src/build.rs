//! Building a database from the `.olean` files of an import closure.

use crate::dtree::{K_ARROW, K_CONST, K_FVAR, K_LIT, K_OTHER, K_PROJ, K_STAR, KeyRec, TrieBuilder};
use crate::error::{Error, Result};
use crate::format::{self, ConstRec, DefaultRec, InstRec, ModuleRec, NONE, flag, kind, sec, vis};
use crate::proof;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use slean_olean::closure::{ClosureModule, ModName, SearchPath, imports_of, open_closure};
use slean_olean::decode::{ConstantInfo, DefinitionSafety, QuotKind, ReducibilityHints};
use slean_olean::ext::{Key, Literal, Scoped};
use slean_olean::term::TermsSink;
use slean_olean::{ModuleData, Ptr};
use slean_term::{ExprId, NameId, Store, TermsMut};
use std::time::{Duration, Instant};

type CI = ConstantInfo<NameId, ExprId>;

/// What a build produced, for reports.
#[derive(Debug, Default)]
pub struct BuildStats {
    pub modules: usize,
    pub constants: usize,
    pub proofs: usize,
    pub proof_bytes: usize,
    pub instances: usize,
    pub term_bytes: usize,
    pub total_bytes: usize,
    pub open_closure: Duration,
    pub decode_interfaces: Duration,
    pub freeze: Duration,
    pub encode_proofs: Duration,
    pub assemble: Duration,
}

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

/// Build a database for the closure of `roots`. Returns the file's bytes.
pub fn build(search: &SearchPath, roots: &[ModName]) -> Result<(Vec<u8>, BuildStats)> {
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

    // Phase 1: every module's interface terms into one shared store.
    let t = Instant::now();
    let store = Store::new();
    let outs: Vec<ModOut> = closure
        .par_iter()
        .map_init(
            || store.builder(),
            |b, m| -> Result<ModOut> {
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
                    let public = ModuleData::read(img, img.parts()[0].root())
                        .map_err(|e| e.in_file(&m.path))?;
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
                drop(dec);
                let mut name = NameId::ANONYMOUS;
                for c in &m.name {
                    name = b.mk_name_str(name, c);
                }
                let imports = imports_of(img, &m.data)?
                    .into_iter()
                    .zip(&m.data.imports)
                    .map(|(n, i)| {
                        let f = u8::from(i.import_all)
                            | u8::from(i.is_exported) << 1
                            | u8::from(i.is_meta) << 2;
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
                })
            },
        )
        .collect::<Result<_>>()?;
    stats.decode_interfaces = t.elapsed();

    let t = Instant::now();
    let frozen = store.freeze();
    stats.freeze = t.elapsed();

    // Phase 2: proofs, each decoded into a worker's overlay on the frozen store and encoded as
    // the objects it adds.
    let t = Instant::now();
    let blobs: Vec<Vec<Vec<u8>>> = closure
        .par_iter()
        .zip(&outs)
        .map_init(
            || frozen.local(),
            |local, (m, out)| -> Result<Vec<Vec<u8>>> {
                let mut v = Vec::new();
                for (_, proof, _) in &out.consts {
                    let Some(p) = proof else { continue };
                    let root = {
                        let mut sink = TermsSink(&mut *local);
                        let mut dec = slean_olean::decode::Decoder::new(&m.image, &mut sink);
                        dec.expr(*p).map_err(|e| e.in_file(&m.path))?
                    };
                    v.push(proof::encode(&*local, root));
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
    let mut proof_offsets: Vec<u8> = Vec::new();
    let mut proofs: Vec<u8> = Vec::new();
    let mut nproofs = 0u32;
    let counts = frozen.counts();
    let mut name_first = vec![0u32; counts.names as usize];
    let mut name_last = vec![NONE; counts.names as usize];
    format::put_u64(&mut proof_offsets, 0);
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
            let value = if proof.is_some() {
                let blob = blob_iter.next().expect("one blob per proof");
                proofs.extend_from_slice(blob);
                format::put_u64(&mut proof_offsets, proofs.len() as u64);
                nproofs += 1;
                nproofs - 1
            } else {
                ci.value().map_or(NONE, |e| e.0)
            };
            let rec = encode_const(ci, mi as u32, value, *v, &mut extra)?;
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
            _pad: [0; 2],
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
    let file = format::assemble(
        &lean_version,
        &githash,
        &[
            (sec::TERMS, terms),
            (sec::MODULES, format::records_bytes(&modules)),
            (sec::IMPORTS, imports),
            (sec::CONSTS, format::records_bytes(&consts)),
            (sec::EXTRA, extra_bytes),
            (sec::NAME_FIRST, name_first_bytes),
            (sec::PROOF_OFFSETS, proof_offsets),
            (sec::PROOFS, proofs),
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
        ],
    );
    stats.assemble = t.elapsed();
    stats.total_bytes = file.len();
    Ok((file, stats))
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
            is_reflexive,
            ..
        } => {
            rec.kind = kind::INDUCT;
            rec.flags = u8::from(*is_unsafe) * flag::UNSAFE
                | u8::from(*is_rec) * flag::IS_REC
                | u8::from(*is_reflexive) * flag::IS_REFLEXIVE;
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
            rec.flags = u8::from(*is_unsafe) * flag::UNSAFE | u8::from(*k) * flag::K;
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
