//! spec 043 FR34: what `lake build` does once a module turns out to have stayed as it was wrongly ([`kept`](crate::build::kept)). Each build makes a few of
//! those that it would leave. Where one comes out otherwise, however often it's made, others may have stayed wrongly for the same reason, in this build or in an
//! earlier one. So:
//!
//! - **The find gets a number, which is written into the workspace** ([`found`]) in one step: whoever stops the build after that takes nothing back.
//! - **Each run keeps the last find that it knew of** (`Kept::finds`), and nobody goes by what a run wrote down that knew of another one: a module that stayed as
//!   it was since such a run is out of date ([`is_out`]), and none stays by what such a run asked. That goes for every build from then on, whatever it's asked for.
//!   (Any other module is what its run made of what its trace names, and no find says anything of that.)
//! - **The process that has found one builds once more** (`run::until_nothing_is_found`). By that rule it leaves none: it's stock Lake's build, with nothing left
//!   out, and as that ends, the command ends.
//!
//! That nothing stays wrong behind it: proofs/StayedWrongly.lean. (What another workspace has left in a package or an artifact cache that both use is believed, as
//! by stock Lake, until something is found here, too.)

#![forbid(unsafe_code)]

use crate::build::job_m::{JobM, Store};
use lean_obj::Obj;
use lean_obj::external::{ExternalClass, ExternalValue};
use slean_base::sync::{LazyLock, Mutex, OnceLock};
use std::hash::{BuildHasher as _, RandomState};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

/// The file with the last find's number, in the workspace's `.lake`.
const FILE: &str = "slean-finds";

/// What stands in it below the number, for whoever looks into it.
const WHAT: &str = "`lake build` had left a module as it was, and it came out otherwise when it was built again. \
                    Whatever had stayed as it was until then is built again, too.";

fn file_of(ctx: &Obj) -> PathBuf {
    use lean_types::init::system::file_path::FilePathApi as _;
    let dir = crate::config::workspace::lake_dir(crate::build::kept::field(ctx, 1));
    PathBuf::from(dir.to_string().as_str()).join(FILE)
}

/// A number that nobody has had yet, drawn by chance: not in another workspace, in a copy of this one, or before somebody took the file away, either.
fn drawn() -> u64 {
    RandomState::new().hash_one(FILE).max(1)
}

/// The number that the file `says`, 0 without a file. Where nobody can read it something may have been found of which no run knew: then it's a new one each time.
fn number(says: std::io::Result<String>) -> u64 {
    match says {
        Ok(text) => {
            let number = text.lines().next().and_then(|n| n.parse().ok());
            number.filter(|n| *n != 0).unwrap_or_else(drawn)
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => 0,
        Err(_) => drawn(),
    }
}

/// What a build knows of the modules that it leaves as they are; kept in its store.
#[derive(Default)]
struct Left {
    /// How many it would have left so far.
    many: AtomicU64,
    /// The last find's number, as it was when the build first asked: all that it leaves goes by that.
    last: OnceLock<u64>,
    /// What this build has found itself: what to tell the user of each.
    new: Mutex<Vec<String>>,
}

impl ExternalValue for Left {}

impl Left {
    fn class() -> ExternalClass<Left> {
        static CLASS: LazyLock<ExternalClass<Left>> = LazyLock::new(ExternalClass::of);
        *CLASS
    }
}

/// What the build whose store is `store` knows of them.
pub(crate) fn of(store: &Store) -> Obj {
    crate::build::fetch::kept_in(store, "left", || Left::class().wrap(Left::default()))
}

fn with<R>(left: &Obj, f: impl FnOnce(&Left) -> R) -> R {
    f(Left::class().get(left).expect("what a build leaves"))
}

/// The build would leave one more: how many were there before that.
pub(crate) fn one_more(jm: &JobM<'_>) -> u64 {
    with(&of(jm.store()), |left| {
        left.many.fetch_add(1, Ordering::Relaxed)
    })
}

/// The number of the last find, 0 for none.
pub(crate) fn last(jm: &JobM<'_>) -> u64 {
    let read = || number(crate::plan::obs::read_to_string(file_of(jm.ctx)));
    with(&of(jm.store()), |left| *left.last.get_or_init(read))
}

/// Whether a module is out of date that `stayed` as it was since a run that knew of that find.
pub(crate) fn is_out(jm: &JobM<'_>, stayed: Option<u64>) -> bool {
    let last = last(jm);
    last != 0 && stayed.is_some_and(|knew| knew != last)
}

/// A module would have stayed as it was, and wrongly: `what` tells the user which one, and how it's otherwise.
pub(crate) fn found(jm: &JobM<'_>, what: String) -> std::io::Result<()> {
    let file = file_of(jm.ctx);
    crate::plan::obs::mutate("write", &file);
    slean_base::replace::replace_file(&file, format!("{}\n{WHAT}\n", drawn()).as_bytes())?;
    with(&of(jm.store()), |left| {
        let mut new = left.new.lock().unwrap_or_else(|e| e.into_inner());
        new.push(what);
    });
    Ok(())
}

/// What to tell the user of what a build has found among those that it `left` ([`of`]): then it's to be done once more. None where it hasn't found anything.
pub(crate) fn news(left: &Obj) -> Option<String> {
    let new = with(left, |left| {
        let new = left.new.lock().unwrap_or_else(|e| e.into_inner());
        new.join("\n")
    });
    (!new.is_empty()).then(|| {
        format!(
            "{new}\nEverything that had stayed as it was is built now, too, as by stock Lake. \
             Please tell us, with these files: https://github.com/vjeux/slean/issues"
        )
    })
}

#[cfg(test)]
mod tests {
    use super::number;
    use std::io::{Error, ErrorKind};

    /// spec 043 FR34: without a file nothing was found, and one that nobody can read says each time that something was, of which no run knew.
    #[test]
    fn what_the_file_of_the_finds_says() {
        let says = |text: &str| number(Ok(text.to_string()));
        assert_eq!([says("17\nwhat\n"), says("17")], [17, 17]);
        let fails = |kind: ErrorKind| number(Err(Error::from(kind)));
        assert_eq!(fails(ErrorKind::NotFound), 0);
        let denied = || fails(ErrorKind::PermissionDenied);
        let new = [
            says(""),
            says(""),
            says("what\n17"),
            says("0\n"),
            denied(),
            denied(),
        ];
        let all: std::collections::BTreeSet<u64> = new.into_iter().chain([0, 17]).collect();
        assert_eq!(all.len(), 8);
    }
}
