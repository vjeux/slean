//! The entries that wait, asked for by their names (spec 017 FR59): what's found of one stays at its place ([`Place`]).

use super::{DEFERRED, Deferred, Error, What, bad, cmp_name, with_own};
use lean_obj::{Obj, Value as _};
use lean_types::computed::name_anonymous;
use lean_types::init::prelude::Name;
use slean_base::mem::for_the_process;
use slean_base::shares::Known;
use slean_pack::entries::Named;
use slean_pack::index::function_among;
use slean_pack::terms::TermTables;
use slean_rt::containers::name::{hash_of, quick_cmp};
use slean_rt::containers::sorted::{Place, place_of};
use std::cmp::Ordering;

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
    /// What their file says of them.
    pub(super) fn named(&self) -> Result<Named<'_>, Error> {
        let row = self.what.entries();
        Named::of(&self.pack, row.ok_or_else(|| bad("no entries".into()))?)
    }

    /// How the name of the one at `at` compares with `name`, whose hash it has, by `Name.quickCmp`.
    pub(super) fn parts(&self, at: usize, name: &Name) -> Result<Ordering, Error> {
        let its = self.named()?;
        match its.name(at)? {
            Some(id) => cmp_name(&its.names, id, name),
            None => Ok(quick_cmp(&name_anonymous(), name)),
        }
    }

    /// Their places.
    fn places(&self) -> &[Place] {
        let new = || std::iter::repeat_with(Place::default).take(self.len);
        self.places
            .get_or_init(|| for_the_process(|| new().collect()))
    }

    /// The hash of the name of the one at `at`, which is read in the file once.
    pub(super) fn hash(&self, at: usize) -> Result<u64, Error> {
        self.places()[at].hash(|| self.named()?.hash(at))
    }

    /// Where the one named `name` is among them, as Lean's binary search finds it. Functions are found by the index of the pack's, where that finds the one that the search does: in a module that has them in the
    /// order of their names' hashes. Of others the file is only read for a hash that no search came to before, and for a name with the hash of `name` that nobody has asked for.
    pub(super) fn place_of(&self, name: &Name) -> Result<Option<usize>, Error> {
        if let What::Code(row, module) = self.what
            && self.is_in_order()
        {
            let names = TermTables::of(&self.pack)?;
            let is = |id| Ok(cmp_name(&names, id, name)?.is_eq());
            let hash = hash_of(name.as_obj());
            if let Some(found) = function_among(&self.pack, (module, row), hash, is)? {
                // (A file that somebody has changed on purpose can say another place, or one behind the last: spec 017 FR74.)
                return match found {
                    Some(at) if self.parts(at, name)?.is_ne() => {
                        Err(bad("a function at another place than its index says".into()))
                    }
                    found => Ok(found),
                };
            }
        }
        let (hash, parts) = (|at| self.named()?.hash(at), |at| self.parts(at, name));
        place_of(self.places(), name, hash, parts)
    }

    /// Whether they have one named `name`. Its name is made, and no more of it.
    pub(super) fn has(&self, name: &Name) -> Result<bool, Error> {
        let Some(at) = self.place_of(name)? else {
            return Ok(false);
        };
        let place = &self.places()[at];
        if !place.has_name()
            && let Some(id) = self.named()?.name(at)?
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
        let place = &self.places()[at];
        if let Some(its) = place.entry() {
            return Some(Some(its));
        }
        let entries = self.named().ok()?;
        let (row, id) = (entries.row(at).ok()?, entries.name(at).ok()?);
        // (one that's made when somebody reads it)
        if slean_os::late::is_late(self.array.get().as_obj().addr())
            && let Some(region) = super::region_of(&self.path, &self.pack, 0)
            && let Ok(Some(its)) = region.reference(slean_pack::format::Ref::Value(row))
        {
            return Some(Some(place.entry_at(its)));
        }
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
