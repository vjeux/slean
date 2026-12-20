//! spec 014 FR16, spec 017 FR53 (DEC-9 P2): the modules of a closure that a package pack holds
//! (a release's `lib/lean/core.slean`, a CDN install's pack), read from the pack's rows for
//! leanchecker's fast path ([`super::fast`]). Each module's imports, its parts' headers and its
//! constants come from the pack. The constants are decoded into the store the closure's other
//! modules decode into, with no `.olean` file written and no region cache. A release ships its
//! core only as such a pack, and the fast path that opened every module as an `.olean` file failed
//! on it, so `leanchecker` replayed every declaration on one thread (lean-bench kernel-check:
//! 2.7 s with v4.36.0-slean.1.5.0, 41 s with 1.6.0).

use rayon::prelude::*;
use rustc_hash::FxHashMap;
use slean_olean::closure::ModName;
use slean_pack::adapter::PartInfo;
use slean_pack::format::Ref;
use slean_pack::raw::Pack;
use slean_pack::terms::TermTables;
use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, ExprView, NameView, TermsMut};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};

/// A mapped pack file, as the pack's bytes.
struct Mapped(slean_olean::archive::ReadOnlyMap);

impl AsRef<[u8]> for Mapped {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// A package pack the closure's modules are held in, mapped.
pub(super) struct Package {
    /// The pack's file, as the search path names it.
    pub(super) path: PathBuf,
    pack: Pack,
    parts: Vec<PartInfo>,
    /// Each module row's parts, by index in `parts`.
    parts_of: Vec<Vec<usize>>,
    /// Each module row's last data part (its private level, or its only one): the one that
    /// holds its imports and declares every one of its constants.
    last: Vec<Option<usize>>,
    /// The module rows, by name.
    rows: FxHashMap<ModName, u32>,
}

impl Package {
    /// The package pack at `path` (a compact one through its raw copy, as the importer reads it).
    pub(super) fn open(path: &Path) -> Result<Package, String> {
        let e = |x: &dyn std::fmt::Display| format!("{}: {x}", path.display());
        let raw = slean_pack::install::raw_path(path).map_err(|x| e(&x))?;
        let map = slean_olean::archive::map_readonly(&raw).ok_or_else(|| e(&"cannot be mapped"))?;
        let pack = Pack::open(Arc::new(Mapped(map))).map_err(|x| e(&x))?;
        let parts = slean_pack::adapter::part_infos(&pack).map_err(|x| e(&x))?;
        let tt = TermTables::of(&pack).map_err(|x| e(&x))?;
        let modules = pack.modules().map_err(|x| e(&x))?;
        let n = modules.len() as usize;
        let mut rows = FxHashMap::default();
        for row in 0..n as u32 {
            let name = modules.get(row).map_err(|x| e(&x))?.name;
            rows.insert(components(&tt, name).map_err(|x| e(&x))?, row);
        }
        let mut parts_of = vec![Vec::new(); n];
        let mut last: Vec<Option<usize>> = vec![None; n];
        for (k, p) in parts.iter().enumerate() {
            let m = p.module as usize;
            parts_of
                .get_mut(m)
                .ok_or_else(|| e(&"a part of no module"))?
                .push(k);
            if p.level < 3 && last[m].is_none_or(|q| parts[q].level < p.level) {
                last[m] = Some(k);
            }
        }
        Ok(Package {
            path: path.to_path_buf(),
            pack,
            parts,
            parts_of,
            last,
            rows,
        })
    }

    /// The number of the pack's expression rows: at most this many expressions are decoded from
    /// it.
    pub(super) fn exprs(&self) -> u32 {
        self.pack
            .section(slean_pack::format::SectionKind::Expr)
            .map_or(0, |(_, n)| u32::try_from(n).unwrap_or(u32::MAX))
    }

    /// The row of the module `m`, if the pack holds it.
    pub(super) fn row(&self, m: &ModName) -> Option<u32> {
        self.rows.get(m).copied()
    }

    fn err(&self, x: &dyn std::fmt::Display) -> String {
        format!("{}: {x}", self.path.display())
    }

    /// The modules module `row` imports, in order (its last data part's `imports`).
    pub(super) fn imports(&self, row: u32) -> Result<Vec<ModName>, String> {
        let e = |x: &dyn std::fmt::Display| self.err(x);
        let Some(p) = self.last[row as usize] else {
            return Ok(Vec::new());
        };
        let tt = TermTables::of(&self.pack).map_err(|x| e(&x))?;
        let values = self.pack.values().map_err(|x| e(&x))?;
        let arr = values.get(self.parts[p].imports).map_err(|x| e(&x))?;
        let mut out = Vec::new();
        for f in arr.fields() {
            let Ref::Value(v) = f.map_err(|x| e(&x))? else {
                return Err(e(&"an import that is not an `Import`"));
            };
            let Ref::Name(n) = values.get(v).and_then(|i| i.field(0)).map_err(|x| e(&x))? else {
                return Err(e(&"an import without a module name"));
            };
            out.push(components(&tt, n).map_err(|x| e(&x))?);
        }
        Ok(out)
    }

    /// Whether every part of module `row` has the header slean's reader accepts (`flags`, which
    /// the `.olean` path compares too: [`super::fast`]'s `read_as_lean_does`).
    pub(super) fn check_headers(&self, row: u32) -> Result<(), String> {
        for &k in &self.parts_of[row as usize] {
            let p = &self.parts[k];
            if p.flags != slean_olean_abi::FLAGS {
                return Err(self.err(&format!("a part with olean flags {:#x}", p.flags)));
            }
        }
        Ok(())
    }

    /// Interns the pack's names, levels, strings, level lists, numbers, metadata and syntax into
    /// `b`, a builder of an empty store, each kind in id order, so that each gets its own id
    /// back: the pack's constant rows then name them by the store's ids.
    pub(super) fn thaw_side(&self, b: &mut impl TermsMut) -> Result<(), String> {
        let tt = TermTables::of(&self.pack).map_err(|x| self.err(&x))?;
        tt.thaw_side(b).map_err(|x| self.err(&x))
    }

    /// The constants of each module of `rows`, in their order (theorems with their proofs),
    /// decoded into `store` after [`Package::thaw_side`]: every expression a constant holds is
    /// interned once, on the thread that first needs it.
    pub(super) fn decode(
        &self,
        store: &slean_term::Store,
        rows: &[u32],
    ) -> Result<Vec<Vec<ConstantInfo>>, String> {
        let e = |x: &dyn std::fmt::Display| self.err(x);
        let tt = TermTables::of(&self.pack).map_err(|x| e(&x))?;
        let (_, n) = self
            .pack
            .section(slean_pack::format::SectionKind::Expr)
            .map_err(|x| e(&x))?;
        let memo: Vec<AtomicU32> = (0..n).map(|_| AtomicU32::new(u32::MAX)).collect();
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let lists = self.pack.lists().map_err(|x| e(&x))?;
        let values = self.pack.values().map_err(|x| e(&x))?;
        rows.par_iter()
            .map_init(
                || store.builder(),
                |b, &row| -> Result<Vec<ConstantInfo>, String> {
                    let Some(p) = self.last[row as usize] else {
                        return Ok(Vec::new());
                    };
                    let (start, end) = self.parts[p].consts;
                    (start..end)
                        .map(|i| {
                            let r = consts.get(i).map_err(|x| e(&x))?;
                            let ci = slean_pack::adapter::const_info(&r, &lists, &values)
                                .map_err(|x| e(&x))?;
                            let mut k = slean_olean::decls::to_kernel(&ci).map_err(|x| e(&x))?;
                            map_exprs(&mut k, &mut |x| expr(&tt, b, &memo, x).map_err(|x| e(&x)))?;
                            Ok(k)
                        })
                        .collect()
                },
            )
            .collect()
    }
}

/// The components of name `id` of `tt`, outermost first.
fn components(tt: &TermTables<'_>, mut id: u32) -> Result<ModName, slean_pack::raw::Error> {
    let mut out = Vec::new();
    loop {
        match tt.name(id)?.view() {
            NameView::Anonymous => break,
            NameView::Str(p, s) => {
                out.push(tt.str(s.0)?.to_owned());
                id = p.0;
            }
            NameView::Num(p, k) => {
                out.push(k.to_string());
                id = p.0;
            }
        }
    }
    out.reverse();
    Ok(out)
}

/// Expression row `root` of `tt` interned into `b` (children first, with an explicit stack), its
/// rows' ids in `memo` (`u32::MAX`: not yet), which threads decoding at once share: a row two of
/// them intern gets one id, the store's.
fn expr(
    tt: &TermTables<'_>,
    b: &mut impl TermsMut,
    memo: &[AtomicU32],
    root: ExprId,
) -> Result<ExprId, String> {
    if root == ExprId::NONE {
        return Ok(root);
    }
    let known = |r: u32| -> Result<Option<ExprId>, String> {
        let m = memo
            .get(r as usize)
            .ok_or_else(|| format!("expression row {r} past the table"))?
            .load(Ordering::Relaxed);
        Ok((m != u32::MAX).then_some(ExprId(m)))
    };
    if let Some(id) = known(root.0)? {
        return Ok(id);
    }
    let mut stack: Vec<(u32, bool)> = vec![(root.0, false)];
    let mut done: Vec<ExprId> = Vec::new();
    while let Some((r, expanded)) = stack.pop() {
        if !expanded {
            if let Some(id) = known(r)? {
                done.push(id);
                continue;
            }
            stack.push((r, true));
            let v = tt.expr(r).map_err(|x| x.to_string())?;
            let kids: [Option<ExprId>; 3] = match v {
                ExprView::App(f, a) => [Some(f), Some(a), None],
                ExprView::Lam(_, t, x, _) | ExprView::Pi(_, t, x, _) => [Some(t), Some(x), None],
                ExprView::Let(_, t, v, x, _) => [Some(t), Some(v), Some(x)],
                ExprView::MData(_, x) | ExprView::Proj(_, _, x) => [Some(x), None, None],
                _ => [None, None, None],
            };
            for k in kids.into_iter().flatten().rev() {
                stack.push((k.0, false));
            }
            continue;
        }
        let v = tt.expr(r).map_err(|x| x.to_string())?;
        let n = match v {
            ExprView::App(..) | ExprView::Lam(..) | ExprView::Pi(..) => 2,
            ExprView::Let(..) => 3,
            ExprView::MData(..) | ExprView::Proj(..) => 1,
            _ => 0,
        };
        let base = done.len() - n;
        let mut c = [ExprId::NONE; 3];
        c[..n].copy_from_slice(&done[base..]);
        done.truncate(base);
        let w = match v {
            ExprView::App(..) => ExprView::App(c[0], c[1]),
            ExprView::Lam(x, _, _, bi) => ExprView::Lam(x, c[0], c[1], bi),
            ExprView::Pi(x, _, _, bi) => ExprView::Pi(x, c[0], c[1], bi),
            ExprView::Let(x, _, _, _, nondep) => ExprView::Let(x, c[0], c[1], c[2], nondep),
            ExprView::MData(m, _) => ExprView::MData(m, c[0]),
            ExprView::Proj(s, i, _) => ExprView::Proj(s, i, c[0]),
            leaf => leaf,
        };
        let id = b.intern_expr(w);
        memo[r as usize].store(id.0, Ordering::Relaxed);
        done.push(id);
    }
    done.pop().ok_or_else(|| "an empty expression".to_string())
}

/// Every expression of `c` (its type, its value, its rules' right-hand sides) through `f`.
fn map_exprs(
    c: &mut ConstantInfo,
    f: &mut dyn FnMut(ExprId) -> Result<ExprId, String>,
) -> Result<(), String> {
    match c {
        ConstantInfo::Axiom(v) => v.cval.ty = f(v.cval.ty)?,
        ConstantInfo::Defn(v) => {
            v.cval.ty = f(v.cval.ty)?;
            v.value = f(v.value)?;
        }
        ConstantInfo::Thm(v) => {
            v.cval.ty = f(v.cval.ty)?;
            v.value = f(v.value)?;
        }
        ConstantInfo::Opaque(v) => {
            v.cval.ty = f(v.cval.ty)?;
            v.value = f(v.value)?;
        }
        ConstantInfo::Quot(v) => v.cval.ty = f(v.cval.ty)?,
        ConstantInfo::Induct(v) => v.cval.ty = f(v.cval.ty)?,
        ConstantInfo::Ctor(v) => v.cval.ty = f(v.cval.ty)?,
        ConstantInfo::Rec(v) => {
            v.cval.ty = f(v.cval.ty)?;
            for r in &mut v.rules {
                r.rhs = f(r.rhs)?;
            }
        }
    }
    Ok(())
}
