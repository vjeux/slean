//! The constants of a module that is about to be written, as its files' bytes have them (spec 014 FR99).
//!
//! The files are made of Lean's objects, which can say another thing a moment later: another thread writes over one, or the file's
//! own code does, which saving a module runs. So the objects are made again of the bytes, for nobody else, and what these say is what
//! an importer reads.

use crate::environment::AxiomsSaid;
use crate::unfit::made_of;
use lean_obj::{LArray, LString, Nat, Obj, Value as _};
use lean_types::lean::declaration::ConstantInfo;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::number::{Integer, Natural};
use slean_olean::equiv::EXPORTED_AXIOMS;
use slean_olean::image::{Image, Ptr, check_child};
use slean_olean::image::{TAG_ARRAY, TAG_MAX_CTOR, TAG_MPZ, TAG_STRING};
use slean_olean::module::ModuleData;
use slean_olean::{Error, Result};

/// A module's constants, each with where it is in the image.
type Constants = Vec<(Ptr, ConstantInfo)>;

/// The constants of the module in `img`: those of its last part, which has all of them, and those that the parts before it show
/// otherwise. (Most are shown as they are: the same object.)
pub(crate) fn constants(img: &Image) -> Result<(Constants, Constants)> {
    let mut parts = Vec::new();
    for part in img.parts() {
        let data = ModuleData::read(img, part.root())?;
        slean_olean::agree::listed(img, &data)?;
        parts.push(data.constants);
    }
    let whole = parts.pop().unwrap_or_default();
    let mut seen: FxHashSet<Ptr> = whole.iter().copied().collect();
    let shown = parts.into_iter().flatten().filter(|&c| seen.insert(c));
    let shown: Vec<Ptr> = shown.collect();
    let mut objects = Objects {
        img,
        made: FxHashMap::default(),
    };
    let mut all = |at: Vec<Ptr>| -> Result<Constants> {
        let one = |c| Ok((c, ConstantInfo::from_obj(objects.at(c)?)));
        at.into_iter().map(one).collect()
    };
    Ok((all(whole)?, all(shown)?))
}

/// Whether the list of axioms of each part of the module in `img` is there once and says what `axioms` does, or isn't there where that says
/// nothing.
pub(crate) fn says_axioms(img: &Image, axioms: &AxiomsSaid) -> Result<bool> {
    let mut objects = Objects {
        img,
        made: FxHashMap::default(),
    };
    for part in img.parts() {
        let mut said = Vec::new();
        for (name, entries) in ModuleData::read(img, part.root())?.entries {
            if img.name_is(name, EXPORTED_AXIOMS)? {
                said.push(made_of(&objects.at(entries)?));
            }
        }
        if said != Vec::from_iter(axioms.0) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The objects made of an image's bytes, each once.
struct Objects<'a> {
    img: &'a Image,
    made: FxHashMap<Ptr, Obj>,
}

impl Objects<'_> {
    /// The object at `p`, made if it isn't yet.
    fn known(&self, p: Ptr) -> Option<Obj> {
        match p.unbox() {
            Some(n) => Some(Obj::boxed(n as usize)),
            None => self.made.get(&p).cloned(),
        }
    }

    /// The object at `p`, its parts made before it: without recursion, for a term can be nested deep.
    fn at(&mut self, p: Ptr) -> Result<Obj> {
        let mut todo = vec![p];
        while let Some(&at) = todo.last() {
            if self.known(at).is_some() {
                todo.pop();
                continue;
            }
            let o = self.img.obj(at)?;
            let below = match o.tag() {
                0..=TAG_MAX_CTOR | TAG_ARRAY => o.children(),
                _ => Vec::new(),
            };
            let mut parts = Vec::with_capacity(below.len());
            for &c in &below {
                check_child(at, c)?;
                match self.known(c) {
                    Some(part) => parts.push(part),
                    None => todo.push(c),
                }
            }
            if parts.len() < below.len() {
                continue;
            }
            let made = match o.tag() {
                tag @ 0..=TAG_MAX_CTOR => Obj::new_ctor_from(tag, parts, o.scalars()),
                TAG_ARRAY => LArray::from_vec(parts).into_obj(),
                TAG_STRING => LString::from_bytes(o.str_bytes()?).into_obj(),
                TAG_MPZ => {
                    let (below_zero, limbs) = o.mpz_limbs()?;
                    let n = Integer::new(below_zero, Natural::from_limbs(limbs));
                    Nat::object_of(&n).into_obj()
                }
                tag => {
                    let what = format!("a constant has the object with tag {tag} at {at:?}");
                    return Err(Error::Corrupt(what));
                }
            };
            self.made.insert(at, made);
            todo.pop();
        }
        Ok(self.known(p).expect("made above"))
    }
}
