//! spec 014 FR16, spec 017 FR53 (DEC-9 P2): the modules of a closure that a package pack holds
//! (a release's `lib/lean/core.slean`, a CDN install's pack), read from the pack's rows for
//! leanchecker's fast path ([`super::fast`]). Each module's imports, its parts' headers and its
//! constants come from the pack. The constants go into the store the closure's other modules decode
//! into, or into the overlay of the check that asks for one, each with what it refers to
//! ([`slean_pack::asked`]): no `.olean` file is written, and there's no region cache. A release ships its
//! core only as such a pack, and the fast path that opened every module as an `.olean` file failed
//! on it, so `leanchecker` replayed every declaration on one thread (lean-bench kernel-check:
//! 2.7 s with v4.36.0-slean.1.5.0, 41 s with 1.6.0).

use super::fast::Shown;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names;
use slean_lean::env::import_needs::How;
use slean_pack::adapter::PartInfo;
use slean_pack::asked::{Asked, Ids, InStore};
use slean_pack::format::{Profile, const_kind};
use slean_pack::raw::Pack;
use slean_pack::terms::TermTables;
use slean_term::decl::{ConstantInfo, Parts, Valued};
use slean_term::{Builder, ExprId, ExprView, Local, NameId, NameView, TermsMut};
use std::path::{Path, PathBuf};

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
    /// What the store of the closure has of the pack's names and terms.
    in_store: InStore,
}

/// A constant of a pack: its row, whose name it is in the store, and whether it's a theorem.
#[derive(Clone, Copy)]
pub(super) struct Row {
    pub(super) name: NameId,
    pub(super) row: u32,
    pub(super) is_theorem: bool,
    pub(super) shown: Shown,
}

/// What's made of a theorem's proof before the checks.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Proof {
    /// It's decoded with the theorem.
    Here,
    /// The names of the constants that it names.
    Named,
    /// Nothing.
    Left,
}

/// A constant that's decoded before the checks. Of a theorem without its proof the value is `ExprId::NONE`; with [`Proof::Named`] the constants are
/// there, too, that its proof names, each once.
pub(super) type Decoded = (ConstantInfo, Option<Vec<NameId>>);

/// Each of `names` once, where it's first.
pub(super) fn once(mut names: Vec<NameId>) -> Vec<NameId> {
    let mut met = FxHashSet::default();
    names.retain(|n| met.insert(*n));
    names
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
        let in_store = InStore::of(&TermTables::of(&pack).map_err(|x| e(&x))?);
        Ok(Package {
            path: path.to_path_buf(),
            pack,
            parts,
            parts_of,
            last,
            in_store,
        })
    }

    /// The number of the pack's expression rows: at most this many expressions are decoded from
    /// it.
    pub(super) fn exprs(&self) -> u32 {
        TermTables::of(&self.pack).map_or(0, |tables| tables.n_exprs)
    }

    /// spec 017 FR74: refuses a pack whose contents are not those its content id names, reading all of it; and one whose index has a function twice (spec 014 FR90).
    pub(super) fn is_what_it_says(&self) -> Result<(), String> {
        let said = match self.pack.is_what_it_says() {
            true => self
                .pack
                .has_each_function_once()
                .map_err(|e| e.to_string()),
            false => Err("its contents are not those that its content id names".into()),
        };
        said.map_err(|what| format!("failed to read '{}': {what}", self.path.display()))
    }

    pub(super) fn pack(&self) -> &Pack {
        &self.pack
    }

    /// Whether it's one module's own pack: then its code can be in files beside it (spec 017 FR54).
    pub(super) fn is_a_modules_own(&self) -> bool {
        self.pack.profile == Profile::Module as u8
    }

    /// The parts of module `row`.
    pub(super) fn parts(&self, row: u32) -> impl Iterator<Item = &PartInfo> {
        self.parts_of[row as usize].iter().map(|&k| &self.parts[k])
    }

    /// The part of module `row` that has all of its constants.
    pub(super) fn last_part(&self, row: u32) -> Option<&PartInfo> {
        self.last[row as usize].map(|k| &self.parts[k])
    }

    fn err(&self, x: &dyn std::fmt::Display) -> String {
        format!("{}: {x}", self.path.display())
    }

    /// The modules module `row` imports, in order, and how (its last data part's `imports`).
    pub(super) fn imports(&self, row: u32) -> Result<Vec<(names::Name, How)>, String> {
        match self.last.get(row as usize).copied().flatten() {
            Some(p) => self.part_imports(p),
            None => Err(self.err(&format!("no module row {row}"))),
        }
    }

    /// The modules part `p` imports, in order.
    fn part_imports(&self, p: usize) -> Result<Vec<(names::Name, How)>, String> {
        let imports = slean_pack::adapter::imports_in(&self.pack, self.parts[p].imports);
        let modules = imports.map_err(|x| self.err(&x))?.into_iter();
        let how = |[all, exported, meta]: [bool; 3]| How {
            all,
            exported,
            meta,
        };
        let modules: Vec<_> = modules.map(|(module, its)| (module, how(its))).collect();
        // (none names a file)
        match modules
            .iter()
            .any(|(m, _)| m.parts().any(names::Part::is_number))
        {
            true => Err(self.err(&"a module's name holds a number")),
            false => Ok(modules),
        }
    }

    /// spec 014 FR90: refuses a module whose parts say two things of it ([`slean_olean::agree`]): a part that
    /// shows less has the imports of the last (a pack holds equal values once), and each of its constants is one of
    /// the last part, as that shows it, or the code of one, which v4.33's own library has so; and the module's code
    /// holds none. So does one whose pack finds something else by the names of what it has.
    pub(super) fn agrees(&self, row: u32) -> Result<(), String> {
        use slean_olean::agree::{code_of, shown};
        let e = |x: &dyn std::fmt::Display| self.err(x);
        let parts: Vec<_> = self.parts_of[row as usize]
            .iter()
            .map(|p| &self.parts[*p])
            .collect();
        for p in &parts {
            slean_pack::adapter::is_module_data(&self.pack, p).map_err(|x| e(&x))?;
        }
        self.pack.agrees_by_names(row, &parts).map_err(|x| e(&x))?;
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
                    let source = match tt.name(part.name().0).map_err(|x| e(&x))? {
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
                    let name = tt.kept_name(part.name().0).map_err(|x| e(&x))?;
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

    /// The rows of the constants of module `row`, in their order.
    fn rows(&self, row: u32) -> std::ops::Range<u32> {
        let last = self.last[row as usize].map(|last| self.parts[last].consts);
        last.map_or(0..0, |(start, end)| start..end)
    }

    /// spec 014 FR16: the constants of module `row`, in their order, their names put into the store that `b` fills.
    pub(super) fn constants(&self, b: &mut Builder<'_>, row: u32) -> Result<Vec<Row>, String> {
        let e = |x: &dyn std::fmt::Display| self.err(x);
        let tt = TermTables::of(&self.pack).map_err(|x| e(&x))?;
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let mut into = Asked::into_store(&tt, b, &self.in_store);
        // Of a module with several parts the constants of the first one, and whether each is an axiom there.
        let in_first = |p: &PartInfo| {
            let its = (p.consts.0..p.consts.1).map(|row| {
                let c = consts.get(row)?;
                Ok((c.name, c.kind == const_kind::AXIOM))
            });
            its.collect::<Result<FxHashMap<u32, bool>, slean_pack::raw::Error>>()
        };
        // order: a module has one part of each level (`Pack::open`)
        let first = self.parts(row).min_by_key(|p| p.level);
        let last = self.last_part(row).map(|p| p.level);
        let first = first.filter(|p| Some(p.level) != last);
        let first = first.map(in_first).transpose().map_err(|x| e(&x))?;
        let named = |row: u32| {
            let c = consts.get(row)?;
            let is_an_axiom = c.kind == const_kind::AXIOM;
            Ok(Row {
                name: into.name(NameId(c.name))?,
                row,
                is_theorem: c.kind == const_kind::THM,
                shown: match &first {
                    Some(first) => Shown::of(first.get(&c.name).copied(), is_an_axiom),
                    None => Shown::AsItIs,
                },
            })
        };
        let all: Result<_, slean_pack::raw::Error> = self.rows(row).map(named).collect();
        all.map_err(|x| e(&x))
    }

    /// The constants at the rows `these`, put into the store that `b` fills, each with what's made of its proof if it's a theorem.
    pub(super) fn decoded(
        &self,
        b: &mut Builder<'_>,
        these: impl Iterator<Item = (u32, Proof)>,
    ) -> Result<Vec<Result<Decoded, String>>, String> {
        self.with(|tt| {
            let mut rows = Rows::of(self, Asked::into_store(tt, b, &self.in_store));
            let mut visited = FxHashSet::default();
            let mut one = |row, proof| {
                rows.with_proof = proof == Proof::Here;
                let c = rows.constant(row)?;
                let named = proof == Proof::Named && matches!(c, ConstantInfo::Thm(_));
                let named = named.then(|| rows.named_in_proof(row, &mut visited));
                Ok((c, named.transpose()?))
            };
            let one = |(row, proof)| one(row, proof).map_err(|e: String| self.err(&e));
            Ok(these.map(one).collect())
        })
    }

    /// The constant at `row` for one check, put into its overlay on that store, a theorem without its proof (`ExprId::NONE`).
    pub(super) fn constant_for(
        &self,
        local: &mut Local<'_>,
        row: u32,
    ) -> Result<ConstantInfo, String> {
        self.with(|tt| Rows::of(self, Asked::into_overlay(tt, local, &self.in_store)).constant(row))
    }

    /// The proof of the theorem at `row` for one check, put into its overlay.
    pub(super) fn proof_for(&self, local: &mut Local<'_>, row: u32) -> Result<ExprId, String> {
        self.with(|tt| {
            let mut rows = Rows::of(self, Asked::into_overlay(tt, local, &self.in_store));
            let proof = rows.proof(row)?;
            rows.expr(proof)
        })
    }

    /// What `f` makes of the pack's term tables.
    fn with<R>(&self, f: impl FnOnce(&TermTables<'_>) -> Result<R, String>) -> Result<R, String> {
        let e = |x: &dyn std::fmt::Display| self.err(x);
        let tt = TermTables::of(&self.pack).map_err(|x| e(&x))?;
        f(&tt).map_err(|x| e(&x))
    }
}

/// A pack's constants into a store: the store's names and terms for the pack's rows, and counts of 32 bits.
struct Rows<'a, 't, T, I> {
    of: &'a Package,
    into: Asked<'a, 't, T, I>,
    /// Whether a theorem gets its proof; else its value is `ExprId::NONE`.
    with_proof: bool,
}

impl<'a, 't, T: TermsMut, I: Ids> Rows<'a, 't, T, I> {
    fn of(of: &'a Package, into: Asked<'a, 't, T, I>) -> Self {
        let with_proof = false;
        Rows {
            of,
            into,
            with_proof,
        }
    }

    fn constant(&mut self, row: u32) -> Result<ConstantInfo, String> {
        let pack = &self.of.pack;
        let ci = || {
            let row = pack.consts()?.get(row)?;
            slean_pack::adapter::const_info(&row, &pack.lists()?, &pack.values()?)
        };
        ci().map_err(|x| x.to_string())?.map(self)
    }

    /// The row of the proof of the theorem at `row`.
    fn proof(&self, row: u32) -> Result<ExprId, String> {
        let row = self.of.pack.consts().and_then(|all| all.get(row));
        let row = row.map_err(|x| x.to_string())?;
        match row.kind {
            const_kind::THM => Ok(ExprId(row.value)),
            _ => Err("a proof was asked for of what is no theorem".into()),
        }
    }

    /// The constants that the proof of the theorem at `row` names, each once, in the order of `slean_term::used_constants`: their names are put into the store, the proof isn't.
    fn named_in_proof(
        &mut self,
        row: u32,
        visited: &mut FxHashSet<u32>,
    ) -> Result<Vec<NameId>, String> {
        let tt = self.into.rows;
        visited.clear();
        let mut named = Vec::new();
        let mut left = vec![self.proof(row)?];
        while let Some(e) = left.pop() {
            if !visited.insert(e.0) {
                continue;
            }
            let v = tt.expr(e.0).map_err(|x| x.to_string())?;
            if let ExprView::Const(n, _) | ExprView::Proj(n, ..) = v {
                named.push(self.name(n)?);
            }
            left.extend(v.subterms().into_iter().rev().flatten());
        }
        Ok(once(named))
    }
}

impl<T: TermsMut, I: Ids> Parts<NameId, ExprId, u64> for Rows<'_, '_, T, I> {
    type Name = NameId;
    type Expr = ExprId;
    type Count = u32;
    type Error = String;
    fn name(&mut self, n: NameId) -> Result<NameId, String> {
        self.into.name(n).map_err(|x| x.to_string())
    }
    fn expr(&mut self, e: ExprId) -> Result<ExprId, String> {
        self.into.expr(e).map_err(|x| x.to_string())
    }
    fn value(&mut self, e: ExprId, of: Valued) -> Result<ExprId, String> {
        match of {
            Valued::Theorem if !self.with_proof => Ok(ExprId::NONE),
            _ => self.expr(e),
        }
    }
    fn count(&mut self, c: u64, what: &'static str) -> Result<u32, String> {
        u32::try_from(c).map_err(|_| format!("{what} {c} exceeds 32 bits"))
    }
}
