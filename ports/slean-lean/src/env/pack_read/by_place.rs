//! The entries that wait, asked for by their names (spec 017 FR59): what's found of one stays at its place ([`Place`]).

use super::{DEFERRED, Deferred, Error, NamedEntries, with_own};
use lean_obj::Obj;
use lean_types::init::prelude::Name;
use slean_base::shares::Known;
use slean_rt::containers::sorted::{Place, place_of};

thread_local! {
    /// Some of [`DEFERRED`]'s, which stay for good.
    static KNOWN: Known<&'static Deferred> = Known::default();
}

/// The deferred entries whose array is at `addr`, built or not.
pub(super) fn deferred_at(addr: usize) -> Option<&'static Deferred> {
    let look = || DEFERRED.get(&addr);
    KNOWN
        .try_with(|known| known.get(addr, look))
        .unwrap_or_else(|_| look())
}

impl Deferred {
    /// Their places. The hashes are read out of the file once, when somebody first asks for a name: a search takes a dozen of them, each from another piece of the file.
    pub(super) fn places(&self) -> Result<&[Place], Error> {
        if let Some(its) = self.places.get() {
            return Ok(its);
        }
        let entries = NamedEntries::of(self)?;
        let all = || (0..self.len).map(|at| entries.hash(at).map(Place::new));
        let all = slean_base::mem::for_the_process(|| all().collect::<Result<Box<_>, Error>>())?;
        Ok(self.places.get_or_init(|| all))
    }

    /// Where the one named `name` is among them, as Lean's binary search finds it. The file is only read where the hash is the one of `name`, and nobody has asked for that one yet.
    pub(super) fn place_of(&self, name: &Name) -> Result<Option<usize>, Error> {
        place_of(self.places()?, name, |at| {
            NamedEntries::of(self)?.parts(at, name)
        })
    }

    /// Whether they have one named `name`. Its name is made, and no more of it.
    pub(super) fn has(&self, name: &Name) -> Result<bool, Error> {
        let Some(at) = self.place_of(name)? else {
            return Ok(false);
        };
        let place = &self.places()?[at];
        if !place.has_name()
            && let Some(id) = NamedEntries::of(self)?.name(at)?
            && let Some(Ok(its)) = with_own(&self.path, &self.pack, |own| own.with(|b| b.name(id)))
        {
            place.name_is(&its);
        }
        Ok(true)
    }

    /// The one named `name`, built alone, once: `Some(None)`, there's none; `None`, it can't be read.
    pub(super) fn entry(&self, name: &Name) -> Option<Option<Obj>> {
        let Some(at) = self.place_of(name).ok()? else {
            return Some(None);
        };
        let place = &self.places().ok()?[at];
        if let Some(its) = place.entry() {
            return Some(Some(its));
        }
        let entries = NamedEntries::of(self).ok()?;
        let (row, id) = (entries.row(at).ok()?, entries.name(at).ok()?);
        // (both are closed once this is back, and only then does anybody else get them)
        let made = with_own(&self.path, &self.pack, |own| {
            own.with(|b| Ok((b.value(row)?, id.map(|id| b.name(id)).transpose()?)))
        });
        let (made, its_name) = made?.ok()?;
        if let Some(its) = &its_name {
            place.name_is(its);
        }
        Some(Some(place.entry_is(made)))
    }
}
