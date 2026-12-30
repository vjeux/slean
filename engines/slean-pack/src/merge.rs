//! A library's file, made of its modules' own files (spec 017 FR53): Lean's own library, a package's, or those of several packages.
//!
//! The modules are read one after the other, and each may be gone before the next one is opened. Their rows go into one table of each kind, where equal rows are one
//! ([`Gathered`]); then each gets its number in the file by what is read together ([`crate::form::order`]), and the file is written. What a module's rows say, and
//! so its official files ([`crate::adapter::module_files`]), is what its own file says.

use crate::adapter::{Error, PartInfo, part_infos};
use crate::form::gathered::Gathered;
use crate::form::write::{Beside, library};
use crate::format::{ConstRow, ModuleRow, NONE, SectionKind};
use crate::ilean;
use crate::raw::Pack;
use crate::tables::{Most, number};
use slean_term::{NameId, Store, TermsMut as _};
use std::borrow::Borrow;

type Result<T> = std::result::Result<T, Error>;

/// A module that goes into a library's file.
pub struct Module<'a, P> {
    /// Its own file.
    pub pack: P,
    /// The package that it's of, by Lake's name of it: what an install puts into the directory of each (spec 035 FR22), where the file stands for that one's
    /// modules ([`crate::held`]). `None`: what its own file says, which is none.
    pub package: Option<&'a str>,
    /// Its `.ilean`, as `lean` wrote it, where its own file doesn't have it: the one that's to be there.
    pub ilean: Option<Vec<u8>>,
}

/// The file of `modules`, in this order.
pub fn package(modules: &[&Pack]) -> Result<Vec<u8>> {
    package_of(modules.iter().copied())
}

/// [`package`] of modules that are given one at a time.
pub fn package_of<P: Borrow<Pack>>(modules: impl IntoIterator<Item = P>) -> Result<Vec<u8>> {
    of(modules.into_iter().map(|pack| Module {
        pack,
        package: None,
        ilean: None,
    }))
}

/// [`package_of`], each with its package.
pub fn packages_of<'a, P: Borrow<Pack>>(
    modules: impl IntoIterator<Item = (&'a str, P)>,
) -> Result<Vec<u8>> {
    of(modules.into_iter().map(|(package, pack)| Module {
        pack,
        package: Some(package),
        ilean: None,
    }))
}

/// The file of `modules`, in this order, each read and gone before the next one is asked for.
pub fn of<'a, P: Borrow<Pack>>(
    modules: impl IntoIterator<Item = Module<'a, P>>,
) -> Result<Vec<u8>> {
    below(modules, Most::PACK)
}

/// [`of`], the numbers of its rows below `most` (spec 017 FR71).
fn below<'a, P: Borrow<Pack>>(
    modules: impl IntoIterator<Item = Module<'a, P>>,
    most: Most,
) -> Result<Vec<u8>> {
    let store = Store::new();
    let mut all = Gathered::below(store.builder(), most);
    let mut ileans = ilean::Gathered::default();
    for Module {
        pack,
        package,
        ilean,
    } in modules
    {
        let pack: &Pack = pack.borrow();
        add(&mut all, pack, package, most)?;
        match ilean {
            Some(json) if pack.modules()?.len() == 1 => ileans.add(&json),
            Some(_) => {
                return Err(Error::Unstorable(
                    "an `.ilean` for a file of several modules".into(),
                ));
            }
            None => ileans.add_all_of(pack)?,
        }
    }
    let (ileans, ilean_strings) = ileans.finished();
    let beside = Beside {
        ileans,
        ilean_strings,
        ..Default::default()
    };
    Ok(library(
        all.finished(),
        beside,
        *slean_base::made::number(),
    )?)
}

/// Adds the modules that `pack` has, of `package`, and all that their rows say.
pub(crate) fn add(
    all: &mut Gathered<'_>,
    pack: &Pack,
    package: Option<&str>,
    most: Most,
) -> Result<()> {
    let package = package.map(|of| all.terms.mk_name_str(NameId::ANONYMOUS, of).0);
    let (first_const, first_module) = (all.consts.len(), all.modules.len());
    let map = all.add(pack)?;
    let or_none = |r: u32, new: &dyn Fn(u32) -> std::result::Result<u32, crate::raw::Error>| match r
    {
        NONE => Ok(NONE),
        r => new(r),
    };
    let value = |r| or_none(r, &|r| map.value(r));
    let module = |m: u32| number(SectionKind::Module, first_module + m as usize, most.rows);
    let constant = |c: u32| number(SectionKind::Const, first_const + c as usize, most.rows);
    let range =
        |(from, to): (u32, u32)| Ok::<_, crate::raw::Error>((constant(from)?, constant(to)?));
    let consts = pack.consts()?;
    for c in 0..consts.len() {
        let c = consts.get(c)?;
        all.consts.push(ConstRow {
            name: map.name(c.name)?,
            level_params: map.list(c.level_params)?,
            ty: map.expr(c.ty)?,
            value: or_none(c.value, &|e| map.expr(e))?,
            extra: value(c.extra)?,
            module: module(c.module)?,
            ..c
        });
    }
    all.next_const()?;
    let modules = pack.modules()?;
    for m in 0..modules.len() {
        let m = modules.get(m)?;
        let [exported, server, private] = m.consts;
        let [e0, e1, e2] = m.entries;
        all.modules.push(ModuleRow {
            name: map.name(m.name)?,
            imports: value(m.imports)?,
            consts: [range(exported)?, range(server)?, range(private)?],
            extra_const_names: map.list(m.extra_const_names)?,
            entries: [value(e0)?, value(e1)?, value(e2)?],
            ir: [value(m.ir[0])?, value(m.ir[1])?],
            package: package.map_or_else(|| map.name(m.package), Ok)?,
            ..m
        });
    }
    all.next_module()?;
    for p in part_infos(pack)? {
        all.parts.push(PartInfo {
            imports: map.value(p.imports)?,
            entries: map.value(p.entries)?,
            extra: map.list(p.extra)?,
            consts: range(p.consts)?,
            module: module(p.module)?,
            ..p
        });
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::format::{Level, Ref, const_kind, value_kind};
    use slean_term::LevelId;

    /// How many constants a [`module`] has.
    pub(crate) const VALUES: u32 = 300;

    /// The file of the module whose name has these parts, alone: `VALUES` constants, each with a name, a list and a value of its own.
    pub(crate) fn module(parts: &[&str]) -> Pack {
        let store = Store::new();
        let mut all = Gathered::below(store.builder(), Most::PACK);
        let name = (parts.iter()).fold(NameId::ANONYMOUS, |above, part| {
            all.terms.mk_name_str(above, part)
        });
        let ty = all
            .expr(&slean_term::ExprView::Sort(LevelId::ZERO))
            .unwrap();
        let none = all.values.intern(value_kind::ARRAY, 0, &[], &[]).unwrap();
        let empty = all.lists.intern(&[]).unwrap();
        let mut its = Vec::new();
        for i in 0..VALUES {
            let c = all.terms.mk_name_str(name, &format!("c{i}"));
            let refs = [Ref::Name(c.0), Ref::Scalar(i.into())];
            let v = all
                .values
                .intern(value_kind::CTOR, 0, &refs, &[1; 2])
                .unwrap();
            its.push(Ref::Value(v));
            let level_params = all.lists.intern(&[c.0]).unwrap();
            all.consts.push(ConstRow {
                name: c.0,
                kind: const_kind::AXIOM,
                flags: 0,
                level: 0,
                level_params,
                ty: ty.0,
                value: NONE,
                extra: v,
                module: 0,
            });
        }
        let entries = all.values.intern(value_kind::ARRAY, 0, &its, &[]).unwrap();
        all.modules.push(ModuleRow {
            name: name.0,
            imports: none,
            consts: [(0, VALUES), (VALUES, VALUES), (VALUES, VALUES)],
            extra_const_names: empty,
            entries: [none, NONE, NONE],
            ir: [NONE, NONE],
            ..Default::default()
        });
        all.parts.push(PartInfo {
            level: Level::Exported as u8,
            version: 2,
            flags: 0,
            base_addr: 0x1000_0000,
            lean_version: slean_base::lean_release::VERSION.into(),
            githash: String::new(),
            is_module: false,
            imports: none,
            entries: none,
            extra: empty,
            consts: (0, VALUES),
            module: 0,
        });
        // (what's left of the values: the array of all of them, which nothing in the file names)
        assert_eq!(entries, VALUES + 1);
        let made = library(
            all.finished(),
            Beside::default(),
            *slean_base::made::number(),
        );
        Pack::of_bytes(made.unwrap()).unwrap()
    }

    /// spec 017 FR71: whatever the largest numbers of a library are (its rows, where they begin and end), a merge of modules either writes the file that it writes
    /// without a limit or is an error: up to the last number that the library needs, and that file from there on.
    #[test]
    fn a_merge_out_of_numbers_is_an_error_never_another_pack() {
        let packs = [module(&["A"]), module(&["B", "C"])];
        let modules = || {
            packs.iter().map(|pack| Module {
                pack,
                package: None,
                ilean: None,
            })
        };
        let want = of(modules()).unwrap();
        type Limit = (&'static str, fn(u32) -> Most);
        let limits: [Limit; 2] = [
            ("rows", |rows| Most { rows, ..Most::PACK }),
            ("places", |places| Most {
                places,
                ..Most::PACK
            }),
        ];
        for (name, most) in limits {
            let enough = |n: u32| match below(modules(), most(n)) {
                Ok(b) => {
                    assert!(b == want, "{name} below {n}: another file");
                    true
                }
                Err(Error::Pack(crate::raw::Error::Full { most, .. })) => {
                    assert_eq!(most, n, "{name}");
                    false
                }
                Err(e) => panic!("{name} below {n}: {e}"),
            };
            let (mut lo, mut hi) = (0, 1 << 20);
            assert!(!enough(lo) && enough(hi), "{name}");
            while hi - lo > 1 {
                let mid = (lo + hi) / 2;
                *if enough(mid) { &mut hi } else { &mut lo } = mid;
            }
            // The most rows: the values, each constant's and the empty array; the lists, as many; and one more than the constants, where they end.
            if name == "rows" {
                assert_eq!(hi, 2 * VALUES + 1);
            }
            // Around the first that is enough, and where the numbers are small.
            for n in (1..12).chain(hi - 8..hi + 8) {
                assert_eq!(enough(n), n >= hi, "{name} below {n}");
            }
        }
    }
}
