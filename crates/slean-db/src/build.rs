//! Building a database from the `.olean` files of an import closure.

use crate::error::{Error, Result};
use crate::format::{self, ConstRec, ModuleRec, NONE, flag, kind, sec, vis};
use crate::proof;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use slean_olean::closure::{ModName, SearchPath, imports_of, open_closure};
use slean_olean::decode::{ConstantInfo, DefinitionSafety, QuotKind, ReducibilityHints};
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
