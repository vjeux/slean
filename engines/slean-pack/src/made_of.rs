//! spec 017 FR88: what a module's `lean` made it of, told to the Lake that runs it, in the module's new pack itself, behind its pieces
//! (`crate::form::behind`): the text of its source, its setup file, the packs that it imported, and what it asked them for (spec 043 FR34).
//! Another `lake build`, or an editor, may put others in their places at any time. Lake writes its own records there in the end.

use crate::form::behind;
use crate::raw::Key;
use slean_base::file::FileId;
use slean_base::hash::Digest;
use slean_base::part::Part;
use slean_base::record::Record;
use std::path::{Path, PathBuf};

/// The entry in the list of a file that's no pack: what stands for its path, and which file it is, by what its identity says, as whoever opened it has seen it. (Lake knows
/// its hash, and a run has no need to read all of it for that. A file that somebody has written again since is another one here.)
pub fn file(path: &Path, id: &FileId) -> (Place, [u8; 32]) {
    let path: PathBuf = path.components().collect();
    let mut all = slean_base::hash::digest(path.as_os_str().as_encoded_bytes()).to_vec();
    let place = *all.first_chunk().expect("a digest is longer");
    // (with the path: where nobody may ask a file on Windows, its identity doesn't say its number)
    all.extend(id.words().into_iter().flat_map(u64::to_le_bytes));
    (place, slean_base::hash::digest(&all))
}

/// What stands for a pack's path in the list: a package has thousands of modules, and each says all that it read.
pub type Place = [u8; 16];

/// What stands for the module whose pack is at `path`, however its parts are separated (a package may say `lib/lean/`). An importer that's
/// told of its `.olean` files, and finds the pack in their place, says their path. (Its code may be in packs of its own beside it, which
/// `leanir` writes: each of these has its own place.)
pub fn place(path: &Path) -> Place {
    use slean_base::part::Part;
    let text = path.to_string_lossy();
    let module = match Part::split(&text) {
        Some((module, part)) if !Part::CODE.contains(&part) => module,
        _ => &*text,
    };
    let parts: PathBuf = Path::new(module).components().collect();
    let digest = slean_base::hash::digest(parts.as_os_str().as_encoded_bytes());
    *digest.first_chunk().expect("a digest is longer")
}

/// The files that `lean` was given, as it read them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Given {
    /// Lake's hash of the source's text ([`text_hash`]).
    pub source: u64,
    /// The digest of the setup file. None: Lake gave the setup in memory (spec 017 FR102).
    pub setup: Option<Digest>,
}

/// Lake's hash of the text of a file (`Hash.ofText`).
pub fn text_hash(text: &str) -> u64 {
    crate::records::lake_hash(text.replace("\r\n", "\n").as_bytes())
}

/// What a module was made of.
pub struct MadeOf {
    pub given: Given,
    /// Each pack that was imported, by what stands for its path and its content id; and each file that's none ([`file`]).
    pub packs: Vec<(Place, [u8; 32])>,
    /// spec 043 FR34: what its run asked for, if it wrote that down.
    pub asked: Option<Record>,
}

/// How it begins.
pub(crate) const HEAD: &[u8; 8] = b"SLNMADE2";

/// spec 044 FR22: what a module's part was read from: a pack, by which it is; any
/// other file, by its identity when it was opened. Never by what its path leads to afterwards: a module's
/// pack replaced while an import read it was kept for good, as the file that replaced it (Dec 22).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum ReadFrom {
    Pack(Key),
    File(FileId),
}

/// The pack `bytes` with what's said of it: its module is made of `given`, and has imported `read`, each by its path and what that is.
pub fn with<'a>(
    bytes: Vec<u8>,
    given: Given,
    read: impl Iterator<Item = (&'a str, ReadFrom)>,
) -> std::io::Result<Vec<u8>> {
    let mut all = HEAD.to_vec();
    all.extend(given.source.to_le_bytes());
    all.push(given.setup.is_some().into());
    all.extend(given.setup.unwrap_or_default());
    // (a pack has several regions, a package's one for each of its modules)
    let mut seen = slean_base::hash::table::FxHashSet::default();
    let is_new =
        |(_, from): &(&str, ReadFrom)| matches!(from, ReadFrom::File(_)) || seen.insert(*from);
    let rows: Vec<_> = read.filter(is_new).collect();
    all.extend((rows.len() as u64).to_le_bytes());
    for (path, from) in rows {
        let (place, id) = match from {
            ReadFrom::Pack(key) => (place(path.as_ref()), key.content_id()),
            ReadFrom::File(id) => file(path.as_ref(), &id),
        };
        all.extend(place);
        all.extend(id);
    }
    behind::with(bytes, &all)
}

/// What stands behind the pieces of the pack in `file`, which [`with`] has put there.
fn said(file: &std::fs::File) -> std::io::Result<Vec<u8>> {
    let bad = || std::io::Error::from(std::io::ErrorKind::InvalidData);
    match behind::of(file)?.ok_or_else(bad)? {
        behind::Behind::Whole(said) if said.starts_with(HEAD) => Ok(said),
        _ => Err(bad()),
    }
}

/// Says in the pack `made`, too, of which [`with`] has said the rest, what its module's run asked for, and what it has kept of its commands, if it has.
pub fn write_asked(
    made: &Path,
    record: &Record,
    commands: Option<&Commands>,
) -> std::io::Result<()> {
    let file = std::fs::File::options().read(true).write(true).open(made)?;
    let mut all = said(&file)?;
    all.extend(record.to_bytes());
    match commands {
        Some(commands) => behind::write_with_commands(&file, &commands.to_bytes(), &all),
        None => behind::write(&file, &all),
    }
    .map(drop)
}

/// spec 043 FR39: what a module's file has of the module's commands, for the build that makes it once more after an edit.
pub struct Commands {
    /// What the runs asked that these commands had: a run that gives one back has asked that, too.
    pub asked: Record,
    /// The commands, as slean-lean has them (`reuse::file`).
    pub all: Vec<u8>,
}

impl Commands {
    /// The length of the record, and both.
    pub fn to_bytes(&self) -> Vec<u8> {
        let asked = self.asked.to_bytes();
        [&(asked.len() as u64).to_le_bytes()[..], &asked, &self.all].concat()
    }

    /// What [`Commands::to_bytes`] gave.
    pub fn from_bytes(bytes: &[u8]) -> Option<Commands> {
        let (length, rest) = bytes.split_first_chunk::<8>()?;
        let length = usize::try_from(u64::from_le_bytes(*length)).ok()?;
        let (asked, all) = rest.split_at_checked(length)?;
        Some(Commands {
            asked: Record::from_bytes(asked)?,
            all: all.to_vec(),
        })
    }

    /// The pack that [`Commands::all`] is.
    pub fn opened(all: Vec<u8>) -> Result<crate::raw::Pack, crate::raw::Error> {
        crate::raw::Pack::of_bytes(all)
    }

    /// Those that the module's own pack at `path` has.
    pub fn of_pack(path: &Path) -> Option<Commands> {
        let file = std::fs::File::open(path).ok()?;
        Commands::from_bytes(&behind::commands(&file).ok()??)
    }

    /// What a file has out of which nothing is to be given back.
    pub fn none() -> Commands {
        Commands {
            asked: Record::default(),
            all: Vec::new(),
        }
    }

    /// Gives them to that pack, in the place of those that it has. What stands behind them stays.
    pub fn put_into(&self, path: &Path) -> std::io::Result<()> {
        let file = std::fs::File::options().read(true).write(true).open(path)?;
        slean_base::sync::lock_file(&file, false)?;
        let what = match behind::of(&file)? {
            Some(behind::Behind::Whole(what)) => what,
            Some(behind::Behind::Nothing) => Vec::new(),
            _ => return Err(std::io::ErrorKind::InvalidData.into()),
        };
        behind::write_with_commands(&file, &self.to_bytes(), &what).map(drop)
    }
}

/// What's said of the pack `made`. An error where nothing is.
pub fn read(made: &Path) -> std::io::Result<MadeOf> {
    let bytes = said(&std::fs::File::open(made)?)?;
    let bad = || std::io::Error::from(std::io::ErrorKind::InvalidData);
    let (source, rest) = bytes[HEAD.len()..]
        .split_first_chunk::<8>()
        .ok_or_else(bad)?;
    let (is_a_file, rest) = rest.split_first().ok_or_else(bad)?;
    let (setup, rest) = rest.split_first_chunk::<32>().ok_or_else(bad)?;
    let (many, rest) = rest.split_first_chunk::<8>().ok_or_else(bad)?;
    let many = usize::try_from(u64::from_le_bytes(*many)).ok();
    let rows = many.and_then(|many| rest.split_at_checked(many.checked_mul(48)?));
    let (rows, asked) = rows.ok_or_else(bad)?;
    let (rows, []) = rows.as_chunks::<48>() else {
        return Err(bad());
    };
    let asked = match asked {
        [] => None,
        asked => Some(Record::from_bytes(asked).ok_or_else(bad)?),
    };
    let row = |row: &[u8; 48]| {
        let (place, id) = (row.first_chunk(), row.last_chunk());
        (*place.expect("48 bytes"), *id.expect("48 bytes"))
    };
    let setup = match is_a_file {
        0 => None,
        1 => Some(*setup),
        _ => return Err(bad()),
    };
    let source = u64::from_le_bytes(*source);
    let given = Given { source, setup };
    let packs = rows.iter().map(row).collect();
    Ok(MadeOf {
        given,
        packs,
        asked,
    })
}

/// How old a file under such a name must be to be one that a build left which was stopped: a pack is written once it's all there, and put
/// in its place at once.
const LEFT: std::time::Duration = std::time::Duration::from_secs(3600);

/// Whether `name` is one that a module's file has only while it's made: its pack, a copy of one (`X.slean.last`, spec 043 FR34), or its setup file.
pub fn is_in_the_making(name: &str) -> bool {
    let is_a = |file: &str, part: Part| part.is(file.as_ref());
    slean_base::replace::is_for(name).is_some_and(|file| {
        let pack = file.strip_suffix(".last").unwrap_or(file);
        is_a(pack, Part::Slean) || is_a(file, Part::Setup) || is_a(file, Part::IrSetup)
    })
}

/// Removes what builds that were stopped have left of modules' files in the making in the directory `dir`.
pub fn clear(dir: &Path) {
    for file in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let old = || {
            let written = slean_base::file::written(&file.metadata().ok()?).ok()?;
            written.elapsed().ok().filter(|age| *age > LEFT)
        };
        if is_in_the_making(&file.file_name().to_string_lossy()) && old().is_some() {
            let _ = std::fs::remove_file(file.path());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR88: a module has one place, whichever of its files is named, and no other module has it.
    #[test]
    fn a_module_s_files_are_one_place() {
        let at = |path: &str| place(Path::new(path));
        for file in ["M.olean", "M.olean.server", "M.olean.private", "M.slean"] {
            assert_eq!(
                at(&format!("/p/lib//lean/{file}")),
                at("/p/lib/lean/M.slean")
            );
        }
        for other in [
            "/p/lib/lean/N.slean",
            "/p/lib/lean/A/M.slean",
            "/q/lib/lean/M.slean",
            "/p/lib/lean/M.ir",
            "/p/lib/lean/M.ir.sig",
        ] {
            assert_ne!(at(other), at("/p/lib/lean/M.slean"));
        }
    }

    /// spec 017 FR88: what a build that was stopped has left goes after an hour, and nothing else does.
    #[test]
    fn what_a_stopped_build_left_goes_and_nothing_else() {
        let dir = std::env::temp_dir().join(format!("slean-made-of-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let left = ["M.slean", "M.slean.last", "M.setup.json", "M.irsetup.json"];
        let left = left.map(|name| slean_base::replace::beside(&dir.join(name)));
        let stay = [
            "M.slean",
            "M.slean.last",
            "M.setup.json",
            "M.part",
            "M.olean.0123456789abcdef.part",
        ];
        let stay = stay.map(|name| dir.join(name));
        for file in left.iter().chain(&stay) {
            std::fs::write(file, "").unwrap();
        }
        clear(&dir);
        assert!(left.iter().chain(&stay).all(|file| file.is_file()));
        for file in left.iter().chain(&stay) {
            let long_ago = std::time::SystemTime::now() - 2 * LEFT;
            let file = std::fs::File::options().write(true).open(file).unwrap();
            file.set_modified(long_ago).unwrap();
        }
        clear(&dir);
        assert!(stay.iter().all(|file| file.is_file()));
        assert!(!left.iter().any(|file| file.exists()));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 043 FR39: what a run has kept of its module's commands lies in the module's pack, behind its pieces: the pack is the same without it, and so is what Lake reads behind that.
    #[test]
    fn commands_lie_behind_the_pieces() {
        use slean_base::name;
        let dir =
            std::env::temp_dir().join(format!("slean-made-of-commands-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let own = dir.join("M.slean");
        let bare = crate::adapter::empty_module(&name!("M").into(), Vec::new());
        let id = |bytes: Vec<u8>| {
            crate::raw::Pack::of_bytes(bytes)
                .unwrap()
                .key()
                .content_id()
        };
        let commands = |all: &[u8], n: u64| Commands {
            asked: Record {
                names: [n].into(),
                ..Record::default()
            },
            all: all.to_vec(),
        };
        let given = Given {
            source: 1,
            setup: Some([7; 32]),
        };
        let said = with(bare.clone(), given, std::iter::empty()).unwrap();
        std::fs::write(&own, &said).unwrap();
        assert!(
            Commands::of_pack(&own).is_none(),
            "a module that nobody has edited"
        );
        write_asked(&own, &Record::default(), Some(&commands(b"seven", 7))).unwrap();
        let one = std::fs::read(&own).unwrap();
        assert!(one.starts_with(&bare));
        assert_eq!(id(one.clone()), id(bare.clone()), "it's the same module");
        let is = Commands::of_pack(&own).unwrap();
        assert_eq!((&is.all[..], is.asked.names), (&b"seven"[..], [7].into()));
        assert_eq!(read(&own).unwrap().asked, Some(Record::default()));
        // (longer ones, and shorter ones: what's behind them stays)
        for all in [&[8; 4000][..], b"", b"nine"] {
            commands(all, 8).put_into(&own).unwrap();
            assert_eq!(Commands::of_pack(&own).unwrap().all, all);
            assert_eq!(read(&own).unwrap().asked, Some(Record::default()));
        }
        // one that was cut short, or of which a byte is another, is none, and whoever reads it says so to nobody
        let whole = std::fs::read(&own).unwrap();
        for at in bare.len()..bare.len() + 24 {
            let mut other = whole.clone();
            other[at] ^= 1;
            std::fs::write(&own, &other).unwrap();
            assert!(Commands::of_pack(&own).is_none(), "byte {at}");
            std::fs::write(&own, &whole[..at]).unwrap();
            assert!(Commands::of_pack(&own).is_none(), "cut at {at}");
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// spec 017 FR88: Lake reads what `lean` said in the pack that it made, and an error where it said nothing, or a part of it; the pack is the same.
    #[test]
    fn what_is_said_is_read_again() {
        use slean_base::name;
        let dir = std::env::temp_dir().join(format!("slean-made-of-said-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let made = slean_base::replace::beside(&dir.join("M.slean"));
        assert!(read(&made).is_err());
        let given = Given {
            source: text_hash("a\r\nb"),
            setup: Some([7; 32]),
        };
        assert_eq!(given.source, text_hash("a\nb"));
        let bare = crate::adapter::empty_module(&name!("M").into(), Vec::new());
        std::fs::write(&made, &bare).unwrap();
        assert!(read(&made).is_err(), "nothing said");
        let its = crate::raw::Pack::of_bytes(bare.clone()).unwrap().key();
        let packs = [("/a/lib/lean/N.slean", its), ("/b/lib/lean/N.slean", its)];
        let all = with(
            bare.clone(),
            given,
            packs
                .into_iter()
                .map(|(path, key)| (path, ReadFrom::Pack(key))),
        )
        .unwrap();
        std::fs::write(&made, &all).unwrap();
        let said = read(&made).unwrap();
        assert!(said.given == given && said.asked.is_none());
        // (and of a setup that was in no file)
        let given_in_memory = Given {
            setup: None,
            ..given
        };
        let of_none = with(bare.clone(), given_in_memory, std::iter::empty()).unwrap();
        std::fs::write(&made, of_none).unwrap();
        assert!(read(&made).unwrap().given == given_in_memory);
        std::fs::write(&made, &all).unwrap();
        let its = (place("/a/lib/lean/N.slean".as_ref()), its.content_id());
        assert_eq!(said.packs, [its], "one pack once");
        std::fs::write(&made, &all[..all.len() - 9]).unwrap();
        assert!(read(&made).is_err());
        std::fs::write(&made, &all).unwrap();
        let record = Record {
            names: [7].into(),
            ..Record::default()
        };
        write_asked(&made, &record, None).unwrap();
        assert_eq!(read(&made).unwrap().asked, Some(record));
        let all = std::fs::read(&made).unwrap();
        assert!(all.starts_with(&bare));
        std::fs::write(&made, &all[..all.len() - 1]).unwrap();
        assert!(read(&made).is_err());
        let same = ["/a/lib/lean/M.slean", "/a/lib//lean/./M.slean"].map(|p| place(p.as_ref()));
        assert_eq!(same[0], same[1]);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
