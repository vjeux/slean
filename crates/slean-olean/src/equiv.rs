//! spec 001 FR3 under DEC-7: whether two module files hold the same module but for the proofs of
//! theorems (a theorem's `_proof_N` auxiliary theorems, statements included, being part of its proof). vjeux's Dec 14 decision lets slean prove a theorem differently (omega's pruned case
//! splits) as long as everything else is the reference's, so the files can differ in bytes while
//! holding the same module: the same imports, declaration names, kinds, universe parameters and
//! types, the same values for every declaration but a theorem, and the same extension entries,
//! except that a theorem's axioms (`exportedAxiomsExt`, computed from its proof) may be fewer.

use crate::error::{Result, corrupt};
use crate::image::{Image, Ptr};
use crate::module::ModuleData;
use rustc_hash::FxHashSet;

/// `ConstantInfo.thmInfo`'s constructor index (src/Lean/Declaration.lean).
const THM_INFO: u8 = 2;

/// The name of the extension whose entries are each theorem's axioms.
const EXPORTED_AXIOMS: &str = "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt";

/// spec 001 DEC-9: the extensions whose entries are compiled declarations or their signatures, whose
/// free variables are `_uniq.<N>` names from Lean's name generator (`Core.ngen`): compared entry by
/// entry up to a consistent renaming of those names, each entry on its own (a declaration's free
/// variables are its own: the compiler refreshes them when it reads a declaration back).
const UNIQ_RENAMED: [&str; 3] = [
    "Lean.Compiler.LCNF.baseExt",
    "Lean.Compiler.LCNF.monoExt",
    "Lean.Compiler.LCNF.impureSigExt",
];

/// How two equivalent module files differ.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Equivalence {
    /// The theorems whose proofs differ.
    pub proofs_differ: Vec<String>,
    /// The theorems with fewer axioms in the second file.
    pub fewer_axioms: Vec<String>,
    /// The auxiliary theorems of a theorem's proof (`<theorem>._proof_N`: part of that proof, DEC-7)
    /// whose statements differ.
    pub auxiliaries_differ: Vec<String>,
    /// spec 001 DEC-9: the extensions ([`UNIQ_RENAMED`]) whose entries are the reference's only up to a
    /// consistent renaming of their `_uniq.<N>` free variables.
    pub uniq_renamed: Vec<String>,
}

/// Whether the first image (the reference's module) and the second (slean's) hold the same
/// module but for theorem proofs (see the module doc); `Err` names the first difference.
pub fn equivalent(reference: &Image, slean: &Image) -> Result<Equivalence> {
    let a = ModuleData::read(reference, reference.root())?;
    let b = ModuleData::read(slean, slean.root())?;
    let mut cmp = Cmp {
        a: reference,
        b: slean,
        equal: FxHashSet::default(),
        uniq: None,
    };
    let mut out = Equivalence::default();
    let differ = |what: String| corrupt(format!("the modules differ: {what}"));
    if a.is_module != b.is_module || a.imports.len() != b.imports.len() {
        return Err(differ("their headers".into()));
    }
    for (x, y) in a.imports.iter().zip(&b.imports) {
        if (x.import_all, x.is_exported, x.is_meta) != (y.import_all, y.is_exported, y.is_meta)
            || !cmp.same(x.module, y.module)?
        {
            return Err(differ("their imports".into()));
        }
    }
    for (what, xs, ys) in [
        ("declaration names", &a.const_names, &b.const_names),
        (
            "auxiliary names",
            &a.extra_const_names,
            &b.extra_const_names,
        ),
    ] {
        if xs.len() != ys.len() || !cmp.all_same(xs, ys)? {
            return Err(differ(format!("their {what}")));
        }
    }
    if a.constants.len() != b.constants.len() {
        return Err(differ("their declaration counts".into()));
    }
    // The module's theorems, whose `_proof_N` auxiliaries are parts of their proofs.
    let mut theorems = FxHashSet::default();
    for (&c, &name) in a.constants.iter().zip(&a.const_names) {
        if reference.ctor(c, "ConstantInfo")?.tag() == THM_INFO {
            theorems.insert(reference.name_string(name)?);
        }
    }
    let auxiliary = |name: &str| {
        name.rfind("._proof_")
            .is_some_and(|i| theorems.contains(&name[..i]))
    };
    for ((&x, &y), &name) in a.constants.iter().zip(&b.constants).zip(&a.const_names) {
        let name = reference.name_string(name)?;
        let (cx, cy) = (
            reference.ctor(x, "ConstantInfo")?,
            slean.ctor(y, "ConstantInfo")?,
        );
        if cx.tag() == THM_INFO && cy.tag() == THM_INFO {
            // `TheoremVal`: `toConstantVal` (name, universe parameters, type), `value`, `all`.
            let (tx, ty) = (
                reference.ctor(cx.field(0)?, "TheoremVal")?,
                slean.ctor(cy.field(0)?, "TheoremVal")?,
            );
            if tx.num_objs() != 3 || ty.num_objs() != 3 {
                return Err(differ(format!("the shape of theorem {name}")));
            }
            if !cmp.same(tx.field(2)?, ty.field(2)?)? {
                return Err(differ(format!("the statement of theorem {name}")));
            }
            if !cmp.same(tx.field(0)?, ty.field(0)?)? {
                // `ConstantVal`: `name`, `levelParams`, `type`; an auxiliary's type may differ.
                let (vx, vy) = (
                    reference.ctor(tx.field(0)?, "ConstantVal")?,
                    slean.ctor(ty.field(0)?, "ConstantVal")?,
                );
                if !auxiliary(&name)
                    || vx.num_objs() != 3
                    || vy.num_objs() != 3
                    || !cmp.same(vx.field(0)?, vy.field(0)?)?
                    || !cmp.same(vx.field(1)?, vy.field(1)?)?
                {
                    return Err(differ(format!("the statement of theorem {name}")));
                }
                out.auxiliaries_differ.push(name.clone());
            }
            if !cmp.same(tx.field(1)?, ty.field(1)?)? {
                out.proofs_differ.push(name);
            }
        } else if !cmp.same(x, y)? {
            return Err(differ(format!("declaration {name}")));
        }
    }
    if a.entries.len() != b.entries.len() {
        return Err(differ("their extensions".into()));
    }
    for (&(nx, ex), &(ny, ey)) in a.entries.iter().zip(&b.entries) {
        if !cmp.same(nx, ny)? {
            let names = |img: &Image, es: &[(_, _)]| -> Vec<String> {
                es.iter()
                    .map(|&(n, _)| img.name_string(n).unwrap_or_default())
                    .collect()
            };
            let (ra, sb) = (names(reference, &a.entries), names(slean, &b.entries));
            let i = ra.iter().zip(&sb).position(|(x, y)| x != y).unwrap_or(0);
            return Err(differ(format!(
                "their extensions' names: entry {i} is {} in the reference, {} here (reference {:?}, slean {:?})",
                ra.get(i).cloned().unwrap_or_default(),
                sb.get(i).cloned().unwrap_or_default(),
                &ra[i.saturating_sub(2)..(i + 3).min(ra.len())],
                &sb[i.saturating_sub(2)..(i + 3).min(sb.len())]
            )));
        }
        if cmp.same(ex, ey)? {
            continue;
        }
        let ext = reference.name_string(nx)?;
        if UNIQ_RENAMED.contains(&ext.as_str()) {
            if !same_up_to_uniq(reference, slean, ex, ey)? {
                return Err(differ(format!("the entries of {ext}")));
            }
            out.uniq_renamed.push(ext);
            continue;
        }
        if ext != EXPORTED_AXIOMS {
            return Err(differ(format!("the entries of {ext}")));
        }
        fewer_axioms(&mut cmp, ex, ey, &mut out)?;
    }
    Ok(out)
}

/// `exportedAxiomsExt`'s entries, `(declaration, axioms)` pairs: the same declarations, each
/// with the reference's axioms or some of them (a proof that skips work may use fewer).
fn fewer_axioms(cmp: &mut Cmp<'_>, ex: Ptr, ey: Ptr, out: &mut Equivalence) -> Result<()> {
    let (a, b) = (cmp.a, cmp.b);
    let xs: Vec<Ptr> = a.array(ex)?.collect();
    let ys: Vec<Ptr> = b.array(ey)?.collect();
    let differ = || corrupt("the modules differ: the entries of exportedAxiomsExt");
    if xs.len() != ys.len() {
        return Err(differ());
    }
    for (&x, &y) in xs.iter().zip(&ys) {
        let (px, py) = (a.ctor(x, "Prod")?, b.ctor(y, "Prod")?);
        if !cmp.same(px.field(0)?, py.field(0)?)? {
            return Err(differ());
        }
        let names = |img: &Image, p: Ptr| -> Result<FxHashSet<String>> {
            img.array(p)?.map(|n| img.name_string(n)).collect()
        };
        let (ax, ay) = (names(a, px.field(1)?)?, names(b, py.field(1)?)?);
        if !ay.is_subset(&ax) {
            return Err(differ());
        }
        if ay.len() < ax.len() {
            out.fewer_axioms.push(a.name_string(px.field(0)?)?);
        }
    }
    Ok(())
}

/// spec 001 DEC-9: [`UNIQ_RENAMED`]'s entries, the reference's and slean's, compared one by one, each up to
/// its own consistent renaming of `_uniq.<N>` names (a renaming merging two names or splitting one
/// is no renaming: the entries differ).
fn same_up_to_uniq(a: &Image, b: &Image, ex: Ptr, ey: Ptr) -> Result<bool> {
    let xs: Vec<Ptr> = a.array(ex)?.collect();
    let ys: Vec<Ptr> = b.array(ey)?.collect();
    if xs.len() != ys.len() {
        return Ok(false);
    }
    for (&x, &y) in xs.iter().zip(&ys) {
        let mut cmp = Cmp {
            a,
            b,
            equal: FxHashSet::default(),
            uniq: Some(Uniq::default()),
        };
        if !cmp.same(x, y)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The numbers of the name `_uniq.<N>` (or `_uniq.<N>.<M>…`, a child generator's: LCNF's fresh
/// variables are `_uniq.318.245`) at `p` in `img`, innermost last, else `None`: `Name.num` objects
/// of small numbers down to `Name.str .anonymous "_uniq"`.
fn uniq_number(img: &Image, p: Ptr) -> Result<Option<Vec<u64>>> {
    let inside = |q: Ptr| !q.is_scalar() && img.part_of(q.0).is_some();
    let mut numbers = Vec::new();
    let mut q = p;
    loop {
        if !inside(q) {
            return Ok(None);
        }
        let o = img.obj(q)?;
        if !o.is_ctor() || o.num_objs() != 2 {
            return Ok(None);
        }
        let (prefix, last) = (o.field(0)?, o.field(1)?);
        match o.tag() {
            2 => match last.unbox() {
                Some(n) => numbers.push(n),
                None => return Ok(None),
            },
            1 if !numbers.is_empty() && prefix == Ptr::boxed(0) && inside(last) => {
                if img.str(last)? != "_uniq" {
                    return Ok(None);
                }
                numbers.reverse();
                return Ok(Some(numbers));
            }
            _ => return Ok(None),
        }
        q = prefix;
    }
}

/// A renaming of `_uniq.<N>` names being built, both ways (each name of one side stands for one
/// name of the other).
#[derive(Default)]
struct Uniq {
    ab: rustc_hash::FxHashMap<Vec<u64>, Vec<u64>>,
    ba: rustc_hash::FxHashMap<Vec<u64>, Vec<u64>>,
}

/// Structural equality of objects across two images, each pair of objects compared once.
struct Cmp<'a> {
    a: &'a Image,
    b: &'a Image,
    /// Pairs found equal, or being compared.
    equal: FxHashSet<(u64, u64)>,
    /// spec 001 DEC-9: with a renaming, two `_uniq.<N>` names are the same when the renaming maps
    /// one to the other (extending it when neither is mapped yet).
    uniq: Option<Uniq>,
}

impl Cmp<'_> {
    fn all_same(&mut self, xs: &[Ptr], ys: &[Ptr]) -> Result<bool> {
        for (&x, &y) in xs.iter().zip(ys) {
            if !self.same(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `x` (of the first image) and `y` (of the second) are the same value: a scalar its
    /// word, an object outside its image (of an imported module, at that module's address) its
    /// address, an object of its image its kind, scalar data and children, compared in turn.
    fn same(&mut self, x: Ptr, y: Ptr) -> Result<bool> {
        let mut added = Vec::new();
        let r = self.same_in(x, y, &mut added);
        if !matches!(r, Ok(true)) {
            // The pairs met before a difference were not all compared to their leaves.
            for p in added {
                self.equal.remove(&p);
            }
        }
        r
    }

    fn same_in(&mut self, x: Ptr, y: Ptr, added: &mut Vec<(u64, u64)>) -> Result<bool> {
        let mut todo = vec![(x, y)];
        while let Some((x, y)) = todo.pop() {
            if x.is_scalar() || y.is_scalar() {
                if x != y {
                    return Ok(false);
                }
                continue;
            }
            let (inside_a, inside_b) =
                (self.a.part_of(x.0).is_some(), self.b.part_of(y.0).is_some());
            if !inside_a || !inside_b {
                if inside_a || inside_b || x != y {
                    return Ok(false);
                }
                continue;
            }
            if self.uniq.is_some()
                && let (Some(i), Some(j)) = (uniq_number(self.a, x)?, uniq_number(self.b, y)?)
            {
                let u = self.uniq.as_mut().expect("a renaming");
                match (u.ab.get(&i), u.ba.get(&j)) {
                    (None, None) => {
                        u.ab.insert(i.clone(), j.clone());
                        u.ba.insert(j, i);
                    }
                    (Some(j2), Some(i2)) if *j2 == j && *i2 == i => {}
                    _ => return Ok(false),
                }
                continue;
            }
            if !self.equal.insert((x.0, y.0)) {
                continue;
            }
            added.push((x.0, y.0));
            let (ox, oy) = (self.a.obj(x)?, self.b.obj(y)?);
            if ox.tag() != oy.tag() || ox.other() != oy.other() {
                return Ok(false);
            }
            let same_data = if ox.is_ctor() {
                ox.num_objs() == oy.num_objs() && ox.scalars() == oy.scalars()
            } else if let (Ok(sx), Ok(sy)) = (ox.str(), oy.str()) {
                sx == sy
            } else if let (Ok(sx), Ok(sy)) = (ox.sarray(), oy.sarray()) {
                sx == sy
            } else if let (Ok(mx), Ok(my)) = (ox.mpz_limbs(), oy.mpz_limbs()) {
                mx == my
            } else {
                // An array, or a runtime object compared by its children.
                ox.array_len().ok() == oy.array_len().ok()
            };
            let (cx, cy) = (ox.children(), oy.children());
            if !same_data || cx.len() != cy.len() {
                return Ok(false);
            }
            todo.extend(cx.into_iter().zip(cy));
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    /// tests/data/equiv: Equiv.lean.txt (lean-bench core/omega's `disj`, its hypotheses named so the
    /// unused-variables linter is quiet, and `def d : Nat := 1`) compiled by Lean v4.36.0
    /// (stock.olean) and by slean with omega's case-split pruning (spec 001 DEC-7, since deleted),
    /// whose pruned proof uses fewer hypotheses (slean.olean: `disj._proof_1_1` has fewer binders); def2.olean is Lean's for the same
    /// file with `d := 2`.
    fn open(name: &str) -> Image {
        let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("tests/data/equiv")
            .join(name);
        Image::open_module(&p).unwrap()
    }

    /// The `_uniq.<N>` names reachable from [`UNIQ_RENAMED`]'s entries in `img`: (extension, entry
    /// index, the name object, `N`).
    fn uniq_names(img: &Image) -> Vec<(String, usize, Ptr, Vec<u64>)> {
        let m = ModuleData::read(img, img.root()).unwrap();
        let mut out = Vec::new();
        for &(n, e) in &m.entries {
            let ext = img.name_string(n).unwrap();
            if !UNIQ_RENAMED.contains(&ext.as_str()) {
                continue;
            }
            for (i, entry) in img.array(e).unwrap().enumerate() {
                let (mut todo, mut seen) = (vec![entry], FxHashSet::default());
                while let Some(p) = todo.pop() {
                    if p.is_scalar() || img.part_of(p.0).is_none() || !seen.insert(p.0) {
                        continue;
                    }
                    if let Some(k) = uniq_number(img, p).unwrap() {
                        out.push((ext.clone(), i, p, k));
                        continue;
                    }
                    todo.extend(img.obj(p).unwrap().children());
                }
            }
        }
        out
    }

    /// `uniq.olean` with each listed `_uniq` name object's number replaced (its `Nat` field: the
    /// object's second word after its header).
    fn renumbered(img: &Image, renames: &[(Ptr, u64)]) -> Image {
        let part = &img.parts()[0];
        let mut bytes = part.bytes().to_vec();
        for &(p, k) in renames {
            let at = (p.0 - part.base()) as usize + 16;
            bytes[at..at + 8].copy_from_slice(&Ptr::boxed(k).0.to_le_bytes());
        }
        Image::from_parts(vec![
            crate::image::Part::from_vec(PathBuf::from("renumbered.olean"), bytes).unwrap(),
        ])
        .unwrap()
    }

    /// spec 001 DEC-9: a module whose compiled declarations' free variables (`_uniq.<N>` in
    /// baseExt, monoExt and impureSigExt, tests/data/equiv/Uniq.lean.txt compiled by Lean v4.36.0)
    /// are renumbered consistently is the reference's module; one where two of a declaration's free
    /// variables become one is not (positive control).
    #[test]
    fn compiled_declarations_compare_up_to_renumbered_free_variables() {
        let stock = open("uniq.olean");
        let names = uniq_names(&stock);
        assert!(names.len() >= 3, "{names:?}");
        let last = |k: &[u64]| *k.last().expect("a number");
        let shifted: Vec<(Ptr, u64)> = names
            .iter()
            .map(|(_, _, p, k)| (*p, last(k) + 1000))
            .collect();
        let e = equivalent(&stock, &renumbered(&stock, &shifted)).unwrap();
        assert!(!e.uniq_renamed.is_empty(), "{e:?}");
        assert!(
            e.uniq_renamed
                .iter()
                .all(|x| UNIQ_RENAMED.contains(&x.as_str())),
            "{e:?}"
        );
        assert_eq!(equivalent(&stock, &stock).unwrap(), Equivalence::default());
        // Two distinct free variables of one entry made one: no renaming maps them.
        let (ext, i, p, _) = names[0].clone();
        let k0 = names[0].3.clone();
        let other = names
            .iter()
            .find(|(x, j, q, k)| {
                *x == ext
                    && *j == i
                    && *q != p
                    && *k != k0
                    && k[..k.len() - 1] == k0[..k0.len() - 1]
            })
            .expect("an entry with two free variables");
        let err = equivalent(&stock, &renumbered(&stock, &[(p, last(&other.3))]))
            .unwrap_err()
            .to_string();
        assert!(err.contains(&format!("the entries of {ext}")), "{err}");
    }

    /// spec 001 DEC-7: a module whose only difference is a theorem's proof is the reference's
    /// module (FR3 under DEC-7); a different definition value is not (positive control).
    #[test]
    fn modules_differing_only_in_proofs_are_equivalent() {
        let stock = open("stock.olean");
        let e = equivalent(&stock, &open("slean.olean")).unwrap();
        assert_eq!(e.auxiliaries_differ, vec!["disj._proof_1_1".to_string()]);
        assert!(
            e.proofs_differ.contains(&"disj._proof_1_1".to_string()),
            "{e:?}"
        );
        assert_eq!(
            equivalent(&stock, &open("stock.olean")).unwrap(),
            Equivalence::default()
        );
        let err = equivalent(&stock, &open("def2.olean"))
            .unwrap_err()
            .to_string();
        assert!(err.contains("declaration d"), "{err}");
    }
}
