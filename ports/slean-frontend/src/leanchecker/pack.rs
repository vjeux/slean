//! spec 014 FR16, spec 017 FR53 (DEC-9 P2): the modules of a closure that a package pack holds
//! (a release's `lib/lean/core.slean`, a CDN install's pack), read from the pack's rows for
//! leanchecker's fast path ([`super::fast`]). Each module's imports, its parts' headers and its
//! constants come from the pack. The constants are decoded into the store the closure's other
//! modules decode into, with no `.olean` file written and no region cache. A release ships its
//! core only as such a pack, and the fast path that opened every module as an `.olean` file failed
//! on it, so `leanchecker` replayed every declaration on one thread (lean-bench kernel-check:
//! 2.7 s with v4.36.0-slean.1.5.0, 41 s with 1.6.0).

use rustc_hash::FxHashMap;
use slean_olean::closure::ModName;
use slean_pack::adapter::PartInfo;
use slean_pack::format::Ref;
use slean_pack::raw::Pack;
use slean_pack::terms::{TermMap, TermTables};
use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, ExprView, NameView, NatValue, TermsMut};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};

/// A package pack the closure's modules are held in, mapped.
pub(super) struct Package {
    /// The pack's file, as the search path names it.
    pub(super) path: PathBuf,
    pack: std::sync::Arc<Pack>,
    parts: Vec<PartInfo>,
    /// Each module row's parts, by index in `parts`.
    parts_of: Vec<Vec<usize>>,
    /// Each module row's last data part (its private level, or its only one): the one that
    /// holds its imports and declares every one of its constants.
    last: Vec<Option<usize>>,
    /// The store's ids of the pack's names, levels, strings, level lists, numbers and metadata,
    /// when they are not the pack's own ([`Package::thaw_mapped`]: a pack after the first of a
    /// closure); `None` after [`Package::thaw_side`].
    map: Option<TermMap>,
}

impl Package {
    /// The pack at `path`, where an import finds it, opened as an import opens it.
    pub(super) fn open(path: &Path) -> Result<Package, String> {
        let e = |x: &dyn std::fmt::Display| format!("{}: {x}", path.display());
        let pack = slean_lean::env::pack_read::open_pack(path).map_err(super::fast::text_of)?;
        let parts = slean_pack::adapter::part_infos(&pack).map_err(|x| e(&x))?;
        let n = pack.modules().map_err(|x| e(&x))?.len() as usize;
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
            map: None,
        })
    }

    /// The number of the pack's expression rows: at most this many expressions are decoded from
    /// it.
    pub(super) fn exprs(&self) -> u32 {
        self.pack
            .section(slean_pack::format::SectionKind::Expr)
            .map_or(0, |(_, n)| u32::try_from(n).unwrap_or(u32::MAX))
    }

    /// spec 017 FR74: refuses a pack whose contents are not those its content id names, reading all of it.
    pub(super) fn is_what_it_says(&self) -> Result<(), String> {
        if self.pack.is_what_it_says() {
            return Ok(());
        }
        let path = self.path.display();
        let what = "its contents are not those that its content id names";
        Err(format!("failed to read '{path}': {what}"))
    }

    fn err(&self, x: &dyn std::fmt::Display) -> String {
        format!("{}: {x}", self.path.display())
    }

    /// The modules module `row` imports, in order (its last data part's `imports`).
    pub(super) fn imports(&self, row: u32) -> Result<Vec<ModName>, String> {
        match self.last.get(row as usize).copied().flatten() {
            Some(p) => self.part_imports(p),
            None => Err(self.err(&format!("no module row {row}"))),
        }
    }

    /// The modules part `p` imports, in order.
    fn part_imports(&self, p: usize) -> Result<Vec<ModName>, String> {
        let e = |x: &dyn std::fmt::Display| self.err(x);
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

    /// spec 014 FR90: refuses a module whose parts say two things of it ([`slean_olean::agree`]): a part that
    /// shows less has the imports of the last (a pack holds equal values once), and each of its constants is one of
    /// the last part, as that shows it, or the code of one, which v4.33's own library has so; and the module's code
    /// holds none.
    pub(super) fn agrees(&self, row: u32) -> Result<(), String> {
        use slean_olean::agree::{code_of, shown};
        let e = |x: &dyn std::fmt::Display| self.err(x);
        let Some(last) = self.last[row as usize] else {
            return Ok(());
        };
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let lists = self.pack.lists().map_err(|x| e(&x))?;
        let values = self.pack.values().map_err(|x| e(&x))?;
        let constant = |i: u32| {
            let row = consts.get(i).map_err(|x| e(&x))?;
            slean_pack::adapter::const_info(&row, &lists, &values).map_err(|x| e(&x))
        };
        let of = |p: usize| self.parts[p].consts.0..self.parts[p].consts.1;
        let mut held = FxHashMap::default();
        let parts = &self.parts_of[row as usize];
        for &p in parts.iter().filter(|&&p| p != last) {
            if self.parts[p].level > 2 && Some(&p) == parts.last() && !of(p).is_empty() {
                return Err(e(&"the module's code holds a constant"));
            }
            if self.parts[p].level < 3 && self.parts[p].imports != self.parts[last].imports {
                return Err(e(&"the module's parts have different imports"));
            }
            if held.is_empty() {
                for i in of(last) {
                    held.insert(consts.get(i).map_err(|x| e(&x))?.name, i);
                }
            }
            for i in of(p) {
                let part = constant(i)?;
                let of = |name: u32| held.get(&name).map(|&i| constant(i)).transpose();
                let whole = of(part.name().0)?;
                if !whole.as_ref().is_some_and(|whole| shown(&part, whole)) {
                    let tt = TermTables::of(&self.pack).map_err(|x| e(&x))?;
                    // `f._unsafe_rec`'s `f`
                    let source = match tt.name(part.name().0).map_err(|x| e(&x))?.view() {
                        NameView::Str(f, s) if tt.str(s.0).map_err(|x| e(&x))? == "_unsafe_rec" => {
                            of(f.0)?
                        }
                        _ => None,
                    };
                    if let (Some(whole), Some(f)) = (&whole, &source)
                        && code_of(&part, whole, f)
                    {
                        continue;
                    }
                    let name = slean_pack::adapter::name_string(&tt, part.name().0);
                    let name = name.map_err(|x| e(&x))?;
                    let what = "is another constant in the module's last part, or none";
                    return Err(e(&format!("{name} {what}")));
                }
            }
        }
        Ok(())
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

    /// [`Package::thaw_side`] into a store that holds another pack's already (a closure held in
    /// several packs: a release's `core.slean` and a CDN install's or a package's own pack, a
    /// module's own `.slean`): each row interned gets the id the store gives it, which
    /// [`Package::set_map`] hands [`Package::decode`] to name them by.
    pub(super) fn thaw_mapped(&self, b: &mut impl TermsMut) -> Result<TermMap, String> {
        let tt = TermTables::of(&self.pack).map_err(|x| self.err(&x))?;
        tt.thaw_side_into(b).map_err(|x| self.err(&x))
    }

    /// The store's ids of the pack's rows, [`Package::thaw_mapped`]'s.
    pub(super) fn set_map(&mut self, map: TermMap) {
        self.map = Some(map);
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
        // spec 010 FR58: on the threads the process's budget lends as the decoding gains from them.
        slean_base::concurrency::par_map_init_with_mem(
            rows.len(),
            0,
            || store.builder(),
            |b, j| -> Result<Vec<ConstantInfo>, String> {
                let row = rows[j];
                let Some(p) = self.last[row as usize] else {
                    return Ok(Vec::new());
                };
                let (start, end) = self.parts[p].consts;
                let map = self.map.as_ref();
                (start..end)
                    .map(|i| {
                        let r = consts.get(i).map_err(|x| e(&x))?;
                        let ci = slean_pack::adapter::const_info(&r, &lists, &values)
                            .map_err(|x| e(&x))?;
                        let mut k = slean_olean::decls::to_kernel(&ci).map_err(|x| e(&x))?;
                        if let Some(m) = map {
                            map_names(&mut k, &mut |n| mapped(&m.names, n.0).map_err(|x| e(&x)))?;
                        } else {
                            map_names(&mut k, &mut |n| {
                                tt.check_name(n.0).map(|()| n).map_err(|x| e(&x))
                            })?;
                        }
                        map_exprs(&mut k, &mut |x| {
                            expr(&tt, map, b, &memo, x).map_err(|x| e(&x))
                        })?;
                        Ok(k)
                    })
                    .collect()
            },
        )
        .into_iter()
        .collect()
    }
}

/// The components of the module name `id` of `tt`, outermost first (no number: none names a file).
fn components(tt: &TermTables<'_>, mut id: u32) -> Result<ModName, String> {
    let mut out = Vec::new();
    loop {
        match tt.name(id).map_err(|e| e.to_string())?.view() {
            NameView::Anonymous => break,
            NameView::Str(p, s) => {
                out.push(tt.str(s.0).map_err(|e| e.to_string())?.to_owned());
                id = p.0;
            }
            NameView::Num(..) => return Err("a module's name holds a number".into()),
        }
    }
    out.reverse();
    Ok(out)
}

/// The store's id of row `id` of a pack's table, as [`Package::thaw_mapped`] interned it.
fn mapped<T: Copy>(table: &[T], id: u32) -> Result<T, String> {
    table
        .get(id as usize)
        .copied()
        .ok_or_else(|| format!("row {id} past its table of {}", table.len()))
}

/// The view `v` of an expression row with the store's ids of what it names (its children are
/// the store's already), through `m` ([`Package::thaw_mapped`]).
fn view_mapped(m: &TermMap, v: ExprView) -> Result<ExprView, String> {
    let n = |x: slean_term::NameId| mapped(&m.names, x.0);
    Ok(match v {
        ExprView::Sort(l) => ExprView::Sort(mapped(&m.levels, l.0)?),
        ExprView::Const(c, ls) => ExprView::Const(n(c)?, mapped(&m.lists, ls.0)?),
        ExprView::Lam(x, t, b, bi) => ExprView::Lam(n(x)?, t, b, bi),
        ExprView::Pi(x, t, b, bi) => ExprView::Pi(n(x)?, t, b, bi),
        ExprView::Let(x, t, v, b, nondep) => ExprView::Let(n(x)?, t, v, b, nondep),
        ExprView::Proj(s, i, x) => ExprView::Proj(n(s)?, i, x),
        ExprView::Str(s) => ExprView::Str(mapped(&m.strs, s.0)?),
        ExprView::Nat(NatValue::Big(k)) => ExprView::Nat(NatValue::Big(mapped(&m.nats, k.0)?)),
        ExprView::MData(d, x) => ExprView::MData(mapped(&m.mdatas, d.0)?, x),
        other => other,
    })
}

/// Expression row `root` of `tt` interned into `b` (children first, with an explicit stack), its
/// rows' ids in `memo` (`u32::MAX`: not yet), which threads decoding at once share: a row two of
/// them intern gets one id, the store's. With `map`, what each row names gets the store's ids
/// ([`Package::thaw_mapped`]).
fn expr(
    tt: &TermTables<'_>,
    map: Option<&TermMap>,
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
        let w = match map {
            Some(m) => view_mapped(m, w)?,
            None => w,
        };
        let id = b.intern_expr(w);
        memo[r as usize].store(id.0, Ordering::Relaxed);
        done.push(id);
    }
    done.pop().ok_or_else(|| "an empty expression".to_string())
}

/// Every name of `c` (its own, its universe parameters', its block's, its constructors', its
/// inductive type's, its rules' constructors') through `f`.
fn map_names(
    c: &mut ConstantInfo,
    f: &mut dyn FnMut(slean_term::NameId) -> Result<slean_term::NameId, String>,
) -> Result<(), String> {
    let cval = match c {
        ConstantInfo::Axiom(v) => &mut v.cval,
        ConstantInfo::Defn(v) => &mut v.cval,
        ConstantInfo::Thm(v) => &mut v.cval,
        ConstantInfo::Opaque(v) => &mut v.cval,
        ConstantInfo::Quot(v) => &mut v.cval,
        ConstantInfo::Induct(v) => &mut v.cval,
        ConstantInfo::Ctor(v) => &mut v.cval,
        ConstantInfo::Rec(v) => &mut v.cval,
    };
    cval.name = f(cval.name)?;
    for p in cval.level_params.iter_mut() {
        *p = f(*p)?;
    }
    let lists: Vec<&mut Vec<slean_term::NameId>> = match c {
        ConstantInfo::Defn(v) => vec![&mut v.all],
        ConstantInfo::Thm(v) => vec![&mut v.all],
        ConstantInfo::Opaque(v) => vec![&mut v.all],
        ConstantInfo::Induct(v) => vec![&mut v.all, &mut v.ctors],
        ConstantInfo::Rec(v) => {
            for r in v.rules.iter_mut() {
                r.ctor = f(r.ctor)?;
            }
            vec![&mut v.all]
        }
        ConstantInfo::Ctor(v) => {
            v.induct = f(v.induct)?;
            vec![]
        }
        ConstantInfo::Axiom(_) | ConstantInfo::Quot(_) => vec![],
    };
    for l in lists {
        for n in l.iter_mut() {
            *n = f(*n)?;
        }
    }
    Ok(())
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
