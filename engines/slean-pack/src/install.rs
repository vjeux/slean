//! A pack where it is read (spec 017 DEC-15): **[`open`] is the one way to a pack in a file** for all who read one: an import, a compiled program,
//! `leanchecker`, Lake. It has the one form ([`crate::form`]), and is read as it is: nothing is unpacked anywhere, and nothing is written.

use crate::raw::{self, Pack};
use slean_base::file::Place;
use slean_base::open_cache::OpenCache;
use slean_base::sync::Arc;
use slean_olean::file::{self, Version};
use slean_olean::valid_cache::{NO_DIGEST, Policy, known, note};
use std::fmt;
use std::io;
use std::path::{Path, PathBuf};

/// Why a pack can't be read.
#[derive(Debug)]
pub enum Error {
    /// The file could not be read.
    Io(PathBuf, io::Error),
    /// It's no pack, or not one that this slean reads.
    Pack(PathBuf, raw::Error),
    /// spec 017 FR79: what an install brings, in a directory that isn't a package's: whose modules it stands for there,
    /// nobody can say.
    Place(PathBuf),
}

impl Error {
    /// What is wrong with the pack's head or its front; `None` for anything else.
    pub fn of_pack(&self) -> Option<&raw::Error> {
        match self {
            Error::Pack(_, e) => Some(e),
            Error::Io(..) | Error::Place(_) => None,
        }
    }

    /// The file that can't be read.
    pub fn path(&self) -> &Path {
        match self {
            Error::Io(p, _) | Error::Pack(p, _) | Error::Place(p) => p,
        }
    }

    /// What is wrong, without the path.
    pub fn what(&self) -> &dyn fmt::Display {
        match self {
            Error::Io(_, e) => e,
            Error::Pack(_, e) => e,
            Error::Place(_) => {
                &"it holds the modules of packages, and this is no package's directory (`<package>/.lake/build/lib/lean`)"
            }
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.path().display(), self.what())
    }
}

impl std::error::Error for Error {}

/// The Lean core's package pack in a toolchain's `lib/lean`.
pub const CORE: &str = slean_base::part::CORE_PACK;

/// How many packs stay open that nobody has: whoever reads one again soon, the next module's code or its records, finds
/// it.
const KEPT: usize = 8;

/// The packs that the process has open, by which file and version each is.
static PACKS: OpenCache<(Place, Version), (), Pack, Arc<Error>> = OpenCache::new(KEPT);

/// spec 017 FR77: from now on the pack in the file at `path` is open for those alone who have it. Whoever removes the file, or
/// puts another in its place, says so first: some of Windows' disks keep an open file's name after it was removed, and let
/// nobody replace it.
pub fn let_go(path: &Path) {
    if let Ok(its) = file::place_at(path) {
        PACKS.let_go(|pack| pack.is_at(its));
    }
}

/// The pack in the file at `path`: **the one way to it.** Its head and its front are checked, and nothing else is read: each piece is compared with its checksum where
/// somebody reads it. As long as the file is the same version ([`file::open`]) and somebody has the pack, whoever opens it gets that one, by this path or by
/// another one that leads there; so what is made of a pack can be kept by which pack it is ([`Pack::key`]). Of one that the process has, one look at the file says it ([`file::known_at`]).
pub fn open(path: &Path) -> Result<Arc<Pack>, Arc<Error>> {
    if let Some(pack) = file::known_at(path).and_then(|known| PACKS.get(&known, &())) {
        return Ok(pack);
    }
    let file = file::open(path).map_err(|e| Error::Io(path.to_path_buf(), e))?;
    let place = file.place();
    PACKS.get_or_open((place, file.number()), (), || {
        let bad = |e| Error::Pack(path.to_path_buf(), e);
        let pack = Pack::of_the_file(path, &Arc::new(file), place).map_err(bad)?;
        Ok(pack)
    })
}

/// spec 017 FR74: whether the file at `path` is a pack that opens and all of whose pieces are what it says of them. For Lake, which asks whether a module has to be built again, as
/// it asks of an `.olean` file: a build that has nothing to do reads nothing of the module otherwise, and says that all is well. It's found out once for each version
/// of the file, and recorded for this user's other processes as a region found valid is (FR22), by an identity that tells of later changes.
pub fn is_whole(path: &Path) -> bool {
    let is = || {
        let file = file::open(path).ok()?;
        let (id, lasting) = (file.id(), file.told().lasts());
        if lasting && known(&id, Policy::WHOLE) {
            return Some(true);
        }
        let pack = open(path).ok()?;
        let whole = pack.is_at(file.place()) && pack.is_what_it_says();
        if whole && lasting {
            note(&id, Policy::WHOLE, &NO_DIGEST);
        }
        Some(whole)
    };
    is().unwrap_or(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::form::layout::HEAD;
    use slean_base::name;
    use slean_base::names::Name;

    /// A module's own file, whose C is `c`.
    fn module(c: &[u8]) -> Vec<u8> {
        crate::adapter::empty_module(&name!("M").into(), vec![crate::c_text::section(c)])
    }

    /// The file of a package of one module, `name`.
    fn package(name: &Name) -> Vec<u8> {
        let its = Pack::of_bytes(crate::adapter::empty_module(name, Vec::new())).unwrap();
        crate::merge::package(&[&its]).unwrap()
    }

    fn scratch(name: &str) -> PathBuf {
        let d =
            std::env::temp_dir().join(format!("slean-pack-install-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// Whether this process has the file at `path` open.
    #[cfg(target_os = "linux")]
    fn is_open(path: &Path) -> bool {
        let links = std::fs::read_dir("/proc/self/fd").unwrap();
        let mut to = links.filter_map(|link| std::fs::read_link(link.ok()?.path()).ok());
        to.any(|to| to == path)
    }

    /// spec 017 DEC-15, FR83: what an import and the terms need of a module's own file is read at once, and the file isn't open from then on. What lies behind that is
    /// read of the file at the path, where that's still this one. The same pack again has all that this one has, and nothing that was read of this one.
    #[test]
    fn a_modules_own_file_is_read_at_once_and_closed() {
        let d = scratch("own");
        let path = d.join("M.slean");
        let is_open = || {
            let links = std::fs::read_dir("/proc/self/fd").ok()?;
            let mut to = links.filter_map(|link| std::fs::read_link(link.ok()?.path()).ok());
            Some(to.any(|to| to == path))
        };
        std::fs::write(&path, module(b"int x;")).unwrap();
        let pack = open(&path).unwrap();
        let said = |pack: &Pack| {
            let parts = crate::adapter::part_infos(pack).unwrap();
            let names = crate::adapter::module_names(pack).unwrap();
            (parts.len(), names)
        };
        assert_ne!(is_open(), Some(false));
        let again = pack.again().unwrap();
        assert_ne!(is_open(), Some(true), "it's closed");
        assert_eq!(said(&again), said(&pack));
        assert_eq!(said(&pack).0, 1);
        assert_eq!(again.key(), pack.key());
        let c = |pack: &Pack| crate::c_text::in_pack(pack);
        assert_eq!(c(&pack).as_deref(), Some(&b"int x;"[..]));
        // (another file at the path, as long as the first)
        std::fs::write(d.join("new"), module(b"int y;")).unwrap();
        std::fs::rename(d.join("new"), &path).unwrap();
        assert_eq!(c(&again), None, "another file's C");
        assert_eq!(c(&pack).as_deref(), Some(&b"int x;"[..]), "read before");
        let last = again.again().unwrap();
        assert_eq!((said(&last), c(&last)), (said(&pack), None));
        std::fs::remove_dir_all(d).unwrap();
    }

    /// spec 017 FR84: a file that doesn't begin as a pack is none, whatever its length, and what's said of it is what the reader of its bytes says. (Each import asks
    /// this of every module's `.ir` file, a stock toolchain's in most projects.)
    #[test]
    fn a_file_that_begins_as_no_pack_is_none() {
        let d = scratch("no-pack");
        for (name, bytes) in [
            ("M.ir", vec![b'o'; HEAD]),
            ("Big.ir", vec![0; 1 << 20]),
            ("Short.ir", vec![b'o'; HEAD - 1]),
            ("Empty.ir", Vec::new()),
        ] {
            let path = d.join(name);
            std::fs::write(&path, &bytes).unwrap();
            let its_reader = Pack::of_bytes(bytes).err().unwrap();
            let said = open(&path).err().unwrap();
            assert_eq!(said.of_pack(), Some(&its_reader), "{name}");
        }
        std::fs::remove_dir_all(&d).unwrap();
    }

    /// spec 017 FR54: a pack in a file is opened once for all who read it, by its path or another that leads to the
    /// file, and is the same one while somebody has it: Lake's records written into it make it another version of the
    /// same pack. A file put in its place is another pack, though it holds the same.
    #[test]
    fn a_pack_in_a_file_is_opened_once() {
        let d = scratch("once");
        let raw = module(b"int x;");
        let (file, link, next) = (d.join("P.slean"), d.join("link.slean"), d.join("next"));
        std::fs::write(&file, &raw).unwrap();
        std::fs::hard_link(&file, &link).unwrap();
        let before = open(&file).unwrap();
        // (Lake writes a module's records into its pack in place)
        let record = crate::lake_traces::Record {
            data: vec![b'x'; 9000],
            mtime: (1_700_000_000, 0),
        };
        let records = [("M.trace".to_string(), record)].into_iter().collect();
        crate::lake_traces::fill_pack(&file, &records).unwrap();
        let one = open(&file).unwrap();
        assert!(!Arc::ptr_eq(&one, &before));
        assert_eq!(one.key(), before.key());
        // (a file that was just written may still change, and is another version each time then)
        let end = std::time::Instant::now() + std::time::Duration::from_secs(30);
        while !Arc::ptr_eq(&open(&file).unwrap(), &open(&link).unwrap()) {
            assert!(std::time::Instant::now() < end, "two for one file");
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        let two = open(&file).unwrap();
        assert_eq!(two.key(), one.key());
        std::fs::write(&next, &raw).unwrap();
        std::fs::rename(&next, &file).unwrap();
        let other = open(&file).unwrap();
        assert!(!Arc::ptr_eq(&other, &two));
        assert_ne!(other.key(), two.key());
        assert_eq!(other.content_id, two.content_id);
        // One that is cut short is an error with the path once.
        std::fs::write(&next, &raw[..raw.len() - 64]).unwrap();
        let said = open(&next).err().unwrap().to_string();
        let path = next.display().to_string();
        assert!(said.starts_with(&format!("{path}: ")), "{said}");
        assert_eq!(said.matches(&path).count(), 1, "{said}");
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR74: a pack whose front says something else than its identity opens for nobody, whichever byte of it is another. One whose piece is another opens, and isn't whole:
    /// Lake builds that module again. Once a file was found to be whole that's known of it, for as long as it has its identity; Lake's records may be others.
    #[test]
    fn a_byte_that_is_another_is_found() {
        let d = scratch("altered");
        let raw = module(b"int x;");
        let (file, next) = (d.join("P.slean"), d.join("next"));
        let put = |b: &[u8]| {
            std::fs::write(&next, b).unwrap();
            std::fs::rename(&next, &file).unwrap();
        };
        put(&raw);
        assert!(open(&file).is_ok() && is_whole(&file));
        let front = u32::from_le_bytes(raw[12..16].try_into().unwrap()) as usize;
        let mut opened = 0;
        for at in 0..raw.len() {
            let mut b = raw.clone();
            b[at] ^= 1;
            put(&b);
            assert!(!is_whole(&file), "byte {at}");
            let opens = open(&file).is_ok();
            assert!(
                !opens || at >= HEAD + front,
                "byte {at} of the head or the front"
            );
            opened += usize::from(opens);
        }
        assert_eq!(
            opened,
            raw.len() - HEAD - front,
            "a piece is read by who asks for it"
        );
        assert!(!is_whole(&d.join("nothing")));

        // Lake's records are no part of what it names.
        put(&raw);
        let record = crate::lake_traces::Record {
            data: vec![b'x'; 9000],
            mtime: (1_700_000_000, 0),
        };
        let records = [("M.trace".to_string(), record)].into_iter().collect();
        crate::lake_traces::fill_pack(&file, &records).unwrap();
        assert!(is_whole(&file));

        // Found out once: from then on what is recorded of the file answers. (One that was just written may still change, and isn't recorded.)
        std::thread::sleep(slean_base::file::SETTLED + std::time::Duration::from_millis(100));
        assert!(is_whole(&file));
        let id = file::open(&file).unwrap().id();
        assert!(known(&id, Policy::WHOLE));
        assert!(!known(&id, Policy::DATA), "it is no region");
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR77: a pack that's let go of is open no more once nobody has it, though it was read a moment ago.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_pack_let_go_of_is_open_no_more() {
        let d = scratch("let-go");
        let path = d.join("P.slean");
        std::fs::write(&path, package(&name!("M").into())).unwrap();
        let pack = open(&path).unwrap();
        let_go(&path);
        assert!(is_open(&path), "somebody has it");
        drop(pack);
        assert!(!is_open(&path));
        drop(open(&path).unwrap());
        let_go(&path);
        assert!(!is_open(&path));
        std::fs::remove_dir_all(&d).unwrap();
        let_go(&path);
    }
}
