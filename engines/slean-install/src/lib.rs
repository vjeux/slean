//! The slean bootstrapper (spec 035 FR19): a small binary, not the multi-call toolchain (DEC-3),
//! that installs a slean release where elan keeps its toolchains. It downloads the machine's
//! archive of a release (spec 035), checks it against the release's `SHA256SUMS`, unpacks it as
//! elan 4.5.0 does (the code `xtask release verify` runs too), and makes the toolchain's Lean core
//! pack (`lib/lean/core.slean`, compact in the archive) raw where it is (spec 017 FR52), so that
//! the first `lean` starts at once.
#![forbid(unsafe_code)]

use sha2::{Digest, Sha256};
use std::ffi::OsStr;
use std::io::Read;
use std::path::{Component, Path, PathBuf};

/// The repository releases come from.
pub const REPO: &str = slean_pack::cdn::SLEAN_REPO;

/// The release platform for `(os, arch)`, as archives name it (spec 035 FR3), if slean ships one.
pub fn platform_for(os: &str, arch: &str) -> Option<&'static str> {
    match (os, arch) {
        ("linux", "x86_64") => Some("linux"),
        ("linux", "aarch64") => Some("linux_aarch64"),
        ("macos", "aarch64") => Some("darwin_aarch64"),
        ("macos", "x86_64") => Some("darwin"),
        ("windows", "x86_64") => Some("windows"),
        _ => None,
    }
}

/// The release platform of this machine, as archives name it (spec 035 FR3), if slean ships one.
pub fn platform() -> Option<&'static str> {
    platform_for(std::env::consts::OS, std::env::consts::ARCH)
}

/// The archive's top-level directory: `slean-4.37.0-slean.1.0.0-linux` for tag
/// `v4.37.0-slean.1.0.0` (spec 035 FR3).
pub fn stem(tag: &str, platform: &str) -> String {
    format!("slean-{}-{platform}", tag.trim_start_matches('v'))
}

/// The directory elan installs `<repo>:<tag>` into, under `$ELAN_HOME/toolchains`:
/// `vjeux--slean---v4.37.0-slean.1.0.0`.
pub fn toolchain_dir_name(repo: &str, tag: &str) -> String {
    format!("{}---{tag}", repo.replace('/', "--"))
}

/// `$ELAN_HOME`, else `~/.elan`.
pub fn elan_home() -> Option<PathBuf> {
    use slean_base::env::{ELAN_HOME, HOME, USERPROFILE};
    let set = ELAN_HOME.get().filter(|v| !v.is_empty());
    set.map(PathBuf::from).or_else(|| {
        let home = HOME.get().or_else(|| USERPROFILE.get());
        home.map(|h| PathBuf::from(h).join(".elan"))
    })
}

/// The digest `SHA256SUMS` gives `name` (lines `<hex>  <name>`).
pub fn sums_entry(sums: &str, name: &str) -> Option<String> {
    sums.lines().find_map(|l| {
        let (hex, n) = l.split_once(char::is_whitespace)?;
        (n.trim_start_matches([' ', '*']) == name).then(|| hex.to_ascii_lowercase())
    })
}

/// The SHA-256 of a file, lowercase hex.
pub fn sha256_file(path: &Path) -> Result<String, String> {
    let mut f = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = f
            .read(&mut buf)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Ok(h.finalize()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>())
}

/// elan 4.5.0's `is_plain_name`: one normal component not ending with `.` or ` `.
pub fn is_plain_name(c: Component<'_>) -> bool {
    match c {
        Component::Normal(name) => {
            let mut parsed = Path::new(name).components();
            matches!(parsed.next(), Some(Component::Normal(_)))
                && parsed.next().is_none()
                && !name.to_string_lossy().ends_with(['.', ' '])
        }
        _ => false,
    }
}

/// elan 4.5.0's `strip_first_dir`.
pub fn strip_first_dir(path: &Path) -> Result<PathBuf, String> {
    let mut components = path.components();
    components.next();
    let mut rel = PathBuf::new();
    for c in components {
        match c {
            Component::CurDir => {}
            c if is_plain_name(c) => rel.push(c),
            _ => return Err(format!("invalid path in archive: '{}'", path.display())),
        }
    }
    Ok(rel)
}

/// elan 4.5.0's symlink rule: a target of plain names (and `.`) only, so the link's own
/// directory or below.
pub fn symlink_is_contained(target: &Path) -> bool {
    target
        .components()
        .all(|c| c == Component::CurDir || is_plain_name(c))
}

/// What [`unpack_like_elan`] wrote.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Unpacked {
    pub files: u64,
    pub dirs: u64,
    pub symlinks: u64,
    pub bytes: u64,
}

/// Makes a link to a target (first) at a path (second).
type MakeLink = fn(&Path, &Path) -> std::io::Result<()>;

/// Gives the file `target`, beside `link`, the name `link` too without a symbolic link: a hard link,
/// else a copy.
#[cfg_attr(not(windows), allow(dead_code))]
fn hard_link_or_copy(target: &Path, link: &Path) -> std::io::Result<()> {
    let file = link.with_file_name(target);
    std::fs::hard_link(&file, link).or_else(|_| std::fs::copy(&file, link).map(drop))
}

/// How the bootstrapper makes an archive's links (spec 035 FR38).
#[cfg(unix)]
const LINK: MakeLink = |target, link| std::os::unix::fs::symlink(target, link);

/// How the bootstrapper makes an archive's links (spec 035 FR38): a standard Windows user may make
/// no symbolic link (os error 1314), and the archives up to 1.9.0 hold nine.
#[cfg(windows)]
const LINK: MakeLink = |target, link| {
    std::os::windows::fs::symlink_file(target, link).or_else(|_| hard_link_or_copy(target, link))
};

/// Unpacks a tar stream into `dest` the way elan 4.5.0's `unpack_without_first_dir` does, and
/// checks what elan does not: every entry under the one directory `top`, only files,
/// directories and symlinks (spec 035 FR3).
pub fn unpack_like_elan<R: Read>(r: R, dest: &Path, top: &str) -> Result<Unpacked, String> {
    unpack(r, dest, top, None)
}

/// [`unpack_like_elan`], but with the links made by `link` where it is given, once every file they
/// may name is there (an archive is sorted: `cadical.exe` comes before `lean.exe`).
fn unpack<R: Read>(
    r: R,
    dest: &Path,
    top: &str,
    link: Option<MakeLink>,
) -> Result<Unpacked, String> {
    let mut archive = tar::Archive::new(r);
    let mut u = Unpacked::default();
    let mut links = Vec::new();
    let e = |e: std::io::Error| format!("tar: {e}");
    for entry in archive.entries().map_err(e)? {
        let mut entry = entry.map_err(e)?;
        let rel = entry.path().map_err(e)?.into_owned();
        if rel.components().next() != Some(Component::Normal(OsStr::new(top))) {
            return Err(format!(
                "'{}' is outside the archive's top-level directory {top}",
                rel.display()
            ));
        }
        let stripped = strip_first_dir(&rel)?;
        let kind = entry.header().entry_type();
        if stripped.as_os_str().is_empty() && !kind.is_dir() {
            return Err(format!("invalid path in archive: '{}'", rel.display()));
        }
        if kind.is_hard_link() {
            return Err(format!(
                "unsupported hard link in archive: '{}'",
                rel.display()
            ));
        }
        if kind.is_symlink() {
            let target = entry
                .link_name()
                .map_err(e)?
                .filter(|t| symlink_is_contained(t))
                .ok_or_else(|| format!("invalid symlink in archive: '{}'", rel.display()))?;
            u.symlinks += 1;
            if let Some(link) = link {
                links.push((link, target.into_owned(), stripped));
                continue;
            }
        } else if kind.is_dir() {
            u.dirs += 1;
        } else if kind.is_file() {
            u.files += 1;
            u.bytes += entry.header().size().map_err(e)?;
        } else {
            return Err(format!("'{}': an entry of type {kind:?}", rel.display()));
        }
        let full = dest.join(&stripped);
        if let Some(parent) = full.parent()
            && !parent.exists()
        {
            std::fs::create_dir_all(parent).map_err(e)?;
        }
        entry
            .unpack(&full)
            .map_err(|err| format!("{}: {err}", rel.display()))?;
    }
    for (link, target, rel) in links {
        link(&target, &dest.join(&rel))
            .map_err(|e| format!("{}: a link to {}: {e}", rel.display(), target.display()))?;
    }
    Ok(u)
}

/// Unpacks a `.tar.zst` archive as [`unpack_like_elan`] does, but for the links a standard Windows
/// user may not make ([`LINK`]), decompressing with the libzstd linked in (a machine need not have
/// the `zstd` program).
pub fn unpack_archive(archive: &Path, dest: &Path, top: &str) -> Result<Unpacked, String> {
    let f = std::fs::File::open(archive).map_err(|e| format!("{}: {e}", archive.display()))?;
    let r = std::io::BufReader::with_capacity(1 << 20, f);
    let mut z = zstd::stream::read::Decoder::with_buffer(r)
        .map_err(|e| format!("{}: {e}", archive.display()))?;
    // Any window `zstd --long` writes.
    z.window_log_max(31)
        .map_err(|e| format!("{}: {e}", archive.display()))?;
    unpack(
        std::io::BufReader::with_capacity(1 << 20, z),
        dest,
        top,
        Some(LINK),
    )
}

/// Where a release's assets are: `https://github.com/<repo>/releases/download/<tag>`, or a
/// local copy (`file:///dir`) holding the same files.
#[derive(Clone, Debug)]
pub struct Install {
    pub repo: String,
    pub tag: String,
    /// The assets' base URL; `None` for the repository's release.
    pub base_url: Option<String>,
    pub elan_home: PathBuf,
    pub curl: PathBuf,
    /// Replace an installed toolchain of the same name.
    pub force: bool,
    /// Make the toolchain's Lean core pack raw (spec 017 FR52), so that its first `lean` reads it
    /// as is; `--no-fill` leaves that to the first `lean`.
    pub fill: bool,
}

/// What [`install`] did.
#[derive(Clone, Debug)]
pub struct Installed {
    pub dir: PathBuf,
    pub toolchain: String,
    pub unpacked: Option<Unpacked>,
    /// Whether its Lean core pack (`lib/lean/core.slean`, compact in the archive) was made raw
    /// here (spec 017 FR52), so that its first `lean` unpacks nothing.
    pub core_unpacked: bool,
}

/// The latest release's tag: that of the page GitHub leads to. (Its API answers 60 questions an hour for each internet
/// address, and all of a company may have one.)
pub fn latest_tag(repo: &str, curl: &Path) -> Result<String, String> {
    let url = format!("https://github.com/{repo}/releases/latest");
    let page = slean_pack::cdn::leads_to(curl, &url)?;
    let tag = tag_of(&page).ok_or_else(|| format!("{repo} has no release: {url} leads to {page}"));
    tag.map(str::to_string)
}

/// The tag of the release whose page is `url`.
fn tag_of(url: &str) -> Option<&str> {
    let (_, tag) = url.rsplit_once("/releases/tag/")?;
    (!tag.is_empty() && !tag.contains(['/', '%', '?', '#'])).then_some(tag)
}

/// Installs `opts.tag` for this machine (FR7): downloaded into `$ELAN_HOME/tmp`, checked against
/// `SHA256SUMS`, unpacked beside its place and renamed into it, its Lean core written out.
pub fn install(opts: &Install) -> Result<Installed, String> {
    let platform = platform().ok_or_else(|| {
        format!(
            "slean has no release for {} {}",
            std::env::consts::OS,
            std::env::consts::ARCH
        )
    })?;
    let stem = stem(&opts.tag, platform);
    let name = format!("{stem}.tar.zst");
    let toolchain = toolchain_dir_name(&opts.repo, &opts.tag);
    let toolchains = opts.elan_home.join("toolchains");
    let dir = toolchains.join(&toolchain);
    if dir.join("bin").is_dir() && !opts.force {
        let core_unpacked = unpack_core(opts, &dir)?;
        return Ok(Installed {
            dir,
            toolchain,
            unpacked: None,
            core_unpacked,
        });
    }
    let base = opts.base_url.clone().unwrap_or_else(|| {
        format!(
            "https://github.com/{}/releases/download/{}",
            opts.repo, opts.tag
        )
    });
    let tmp = opts.elan_home.join("tmp");
    std::fs::create_dir_all(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))?;
    let sums_path = tmp.join(format!("{stem}.SHA256SUMS"));
    slean_pack::cdn::curl(&opts.curl, &format!("{base}/SHA256SUMS"), &sums_path, false)?;
    let sums = std::fs::read_to_string(&sums_path).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&sums_path);
    let want = sums_entry(&sums, &name).ok_or_else(|| format!("SHA256SUMS: no {name}"))?;
    let archive = tmp.join(&name);
    let check = |at: &Path| match sha256_file(at)? {
        got if got == want => Ok(()),
        got => Err(format!("{name}: sha256 {got}, but SHA256SUMS says {want}")),
    };
    // spec 035 FR39: what an earlier run got of it is gone on from.
    if !archive.is_file() || check(&archive).is_err() {
        let url = format!("{base}/{name}");
        slean_pack::cdn::download(&opts.curl, &url, &archive, None, None, &check)?;
    }
    std::fs::create_dir_all(&toolchains).map_err(|e| format!("{}: {e}", toolchains.display()))?;
    let part = toolchains.join(format!(".{toolchain}.part.{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&part);
    let unpacked = unpack_archive(&archive, &part, &stem).inspect_err(|_| {
        let _ = std::fs::remove_dir_all(&part);
    })?;
    if dir.exists() {
        std::fs::remove_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    slean_base::replace::place(&part, &dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let _ = std::fs::remove_file(&archive);
    let core_unpacked = unpack_core(opts, &dir)?;
    Ok(Installed {
        dir,
        toolchain,
        unpacked: Some(unpacked),
        core_unpacked,
    })
}

/// spec 035 FR8, spec 017 FR52 (DEC-9's decision 2): the installed toolchain's Lean core pack made
/// raw where it is (`slean_pack::install::open`), unless `--no-fill` leaves that to its first
/// `lean`; whether a compact core was unpacked. One that another release's slean made (spec 017 FR73) is
/// left to its first `lean` too.
fn unpack_core(opts: &Install, dir: &Path) -> Result<bool, String> {
    use slean_pack::{install, raw};
    let core = dir.join("lib/lean").join(install::CORE);
    if !opts.fill || !install::is_compact_file(&core).unwrap_or(false) {
        return Ok(false);
    }
    match install::open(&core) {
        Ok(_) => Ok(true),
        Err(e) if matches!(e.of_pack(), Some(raw::Error::Made | raw::Error::Header(_))) => {
            Ok(false)
        }
        Err(e) => Err(e.to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scratch(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("slean-install-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// spec 035 FR19: the latest release is the one whose page GitHub leads to; a repository without one has a page too.
    #[test]
    fn the_latest_release_is_the_one_of_the_page() {
        let page = "https://github.com/vjeux/slean/releases";
        let tag = format!("{page}/tag/v4.36.0-slean.1.10.0");
        assert_eq!(tag_of(&tag), Some("v4.36.0-slean.1.10.0"));
        let none = [page, &format!("{page}/tag/"), &format!("{page}/tag/a%2Fb")];
        assert_eq!(none.map(tag_of), [None; 3]);
    }

    /// A release directory holding a tiny archive for this machine and its `SHA256SUMS`.
    fn release(d: &Path, tag: &str, corrupt: bool) -> String {
        release_with(d, tag, corrupt, &[])
    }

    /// [`release`] with more files in its toolchain (path under it, bytes).
    fn release_with(d: &Path, tag: &str, corrupt: bool, more: &[(&str, &[u8])]) -> String {
        let stem = stem(tag, platform().unwrap());
        let mut b = tar::Builder::new(Vec::new());
        let base: [(String, &[u8], u32); 2] = [
            (format!("{stem}/bin/lean"), b"#!/bin/sh\n", 0o755),
            (format!("{stem}/lib/lean/Init.olean"), b"olean", 0o644),
        ];
        let more = more
            .iter()
            .map(|(p, body)| (format!("{stem}/{p}"), *body, 0o644));
        for (path, body, mode) in base.into_iter().chain(more) {
            let mut h = tar::Header::new_gnu();
            h.set_size(body.len() as u64);
            h.set_mode(mode);
            h.set_entry_type(tar::EntryType::Regular);
            b.append_data(&mut h, &path, body).unwrap();
        }
        let tarball = b.into_inner().unwrap();
        let rel = d.join("release");
        std::fs::create_dir_all(&rel).unwrap();
        let archive = rel.join(format!("{stem}.tar.zst"));
        let z = zstd::encode_all(&tarball[..], 1).unwrap();
        std::fs::write(&archive, z).unwrap();
        let mut sum = sha256_file(&archive).unwrap();
        if corrupt {
            sum = "0".repeat(64);
        }
        std::fs::write(rel.join("SHA256SUMS"), format!("{sum}  {stem}.tar.zst\n")).unwrap();
        format!("file://{}", rel.display())
    }

    /// spec 035 FR19: the bootstrapper installs a release from its assets where elan finds it,
    /// checked against `SHA256SUMS`, and refuses an archive whose digest differs.
    #[test]
    fn the_bootstrapper_installs_a_checked_release_for_elan() {
        if platform().is_none() {
            return;
        }
        let d = scratch("ok");
        let tag = "v4.37.0-slean.9.9.9";
        let opts = Install {
            repo: REPO.into(),
            tag: tag.into(),
            base_url: Some(release(&d, tag, false)),
            elan_home: d.join("elan"),
            curl: "curl".into(),
            force: false,
            fill: true,
        };
        let done = install(&opts).unwrap();
        assert_eq!(done.toolchain, "vjeux--slean---v4.37.0-slean.9.9.9");
        assert_eq!(done.dir, d.join("elan/toolchains").join(&done.toolchain));
        assert_eq!(
            std::fs::read(done.dir.join("lib/lean/Init.olean")).unwrap(),
            b"olean"
        );
        assert_eq!(done.unpacked.unwrap().files, 2);
        assert!(!done.core_unpacked, "no core pack in this archive");
        let again = install(&opts).unwrap();
        assert!(again.unpacked.is_none(), "installed already");
        // spec 035 FR39: another file is there under the archive's name, shorter or longer, as an
        // earlier run left it.
        let name = format!("{}.tar.zst", stem(tag, platform().unwrap()));
        for bytes in [1, 1 << 20] {
            std::fs::write(d.join("elan/tmp").join(&name), vec![0u8; bytes]).unwrap();
            let forced = Install {
                force: true,
                ..opts.clone()
            };
            assert_eq!(install(&forced).unwrap().unpacked.unwrap().files, 2);
        }
        let bad = scratch("bad");
        let opts = Install {
            base_url: Some(release(&bad, tag, true)),
            elan_home: bad.join("elan"),
            ..opts
        };
        assert!(install(&opts).unwrap_err().contains("SHA256SUMS says"));
        assert!(
            !bad.join("elan/toolchains/vjeux--slean---v4.37.0-slean.9.9.9")
                .exists()
        );
        let _ = std::fs::remove_dir_all(d);
        let _ = std::fs::remove_dir_all(bad);
    }

    /// spec 035 FR8, FR19, spec 017 FR52: a release whose Lean core is a compact pack is installed
    /// with the pack raw, byte for byte the pack it encodes, once; with `--no-fill` it is left
    /// compact, for its first `lean` to unpack, and so is one that another release's slean made, in a form that this one
    /// doesn't know too.
    #[test]
    fn the_bootstrapper_unpacks_a_compact_core() {
        use slean_pack::format::{Profile, Ref, value_kind};
        if platform().is_none() {
            return;
        }
        let mut v = slean_pack::tables::ValueTable::default();
        let a = v
            .intern(value_kind::CTOR, 0, &[Ref::Scalar(1)], &[])
            .unwrap();
        v.intern(
            value_kind::ARRAY,
            0,
            &[Ref::Value(a), Ref::Value(a)],
            &[7; 5],
        )
        .unwrap();
        let sections = slean_pack::write::value_sections(&v).unwrap();
        let raw = slean_pack::write::to_bytes(Profile::Package, "lean v4.36.0", &sections).0;
        let pack = slean_pack::raw::Pack::of_bytes(raw.clone()).unwrap();
        let compact = slean_pack::compact::encode(&pack, 3).unwrap();
        let mut of_another = compact.clone();
        of_another[slean_pack::format::MADE_AT] ^= 1;
        let mut later = compact.clone();
        later[slean_pack::format::MAGIC.len()] ^= 1;
        let core = format!("lib/lean/{}", slean_pack::install::CORE);
        let tag = "v4.36.0-slean.9.9.8";
        for (name, compact, fill) in [
            ("core", &compact, true),
            ("core-no-fill", &compact, false),
            ("core-of-another", &of_another, true),
            ("core-of-a-later-form", &later, true),
        ] {
            let ours = name.starts_with("core-no") || name == "core";
            let d = scratch(name);
            let opts = Install {
                repo: REPO.into(),
                tag: tag.into(),
                base_url: Some(release_with(&d, tag, false, &[(&core, compact)])),
                elan_home: d.join("elan"),
                curl: "curl".into(),
                force: false,
                fill,
            };
            let done = install(&opts).unwrap();
            assert_eq!(done.core_unpacked, fill && ours);
            let installed = std::fs::read(done.dir.join(&core)).unwrap();
            assert_eq!(&installed, if fill && ours { &raw } else { compact });
            assert!(
                !install(&opts).unwrap().core_unpacked,
                "nothing left to unpack"
            );
            let _ = std::fs::remove_dir_all(d);
        }
    }

    /// A tar stream of `top` holding, in this order, `bin/cadical` (a link to `target`), `bin/lean`
    /// and `lib/libz` (a link to a file beside it).
    fn linked_archive(target: &str) -> Vec<u8> {
        let mut b = tar::Builder::new(Vec::new());
        let link = |b: &mut tar::Builder<_>, at: &str, to: &str| {
            let mut h = tar::Header::new_gnu();
            h.set_size(0);
            h.set_mode(0o777);
            h.set_entry_type(tar::EntryType::Symlink);
            b.append_link(&mut h, at, to).unwrap();
        };
        let file = |b: &mut tar::Builder<_>, at: &str, body: &[u8]| {
            let mut h = tar::Header::new_gnu();
            h.set_size(body.len() as u64);
            h.set_mode(0o755);
            h.set_entry_type(tar::EntryType::Regular);
            b.append_data(&mut h, at, body).unwrap();
        };
        link(&mut b, "top/bin/cadical", target);
        file(&mut b, "top/bin/lean", b"the binary");
        file(&mut b, "top/lib/libz.1", b"z");
        link(&mut b, "top/lib/libz", "libz.1");
        b.into_inner().unwrap()
    }

    /// spec 035 FR38 (issue #29): where the user may make no symbolic link, the bootstrapper gives a
    /// link of an archive its file under both names, even one that comes before the file it names;
    /// a target that leaves the directory is refused as before, and so is one that is not there.
    #[test]
    fn the_bootstrapper_installs_links_a_user_may_not_make() {
        let d = scratch("no-links");
        std::fs::create_dir_all(d.join("bin")).unwrap();
        std::fs::create_dir_all(d.join("lib")).unwrap();
        let u = unpack(
            &linked_archive("lean")[..],
            &d,
            "top",
            Some(hard_link_or_copy),
        )
        .unwrap();
        assert_eq!((u.files, u.symlinks), (2, 2));
        for (at, body) in [("bin/cadical", "the binary"), ("lib/libz", "z")] {
            let p = d.join(at);
            assert!(std::fs::symlink_metadata(&p).unwrap().is_file(), "{at}");
            assert_eq!(std::fs::read_to_string(&p).unwrap(), body);
        }
        let refused = |archive: Vec<u8>, what: &str| {
            let d = scratch("no-links-bad");
            std::fs::create_dir_all(d.join("bin")).unwrap();
            let e = unpack(&archive[..], &d, "top", Some(hard_link_or_copy)).unwrap_err();
            assert!(e.contains(what), "{e}");
            let _ = std::fs::remove_dir_all(d);
        };
        refused(linked_archive("../../lean"), "invalid symlink in archive");
        refused(linked_archive("lake"), "cadical: a link to lake");
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR3, FR38: where links can be made, the bootstrapper makes those of the archive.
    #[cfg(unix)]
    #[test]
    fn the_bootstrapper_keeps_links_where_they_can_be_made() {
        let d = scratch("links");
        let tar = linked_archive("lean");
        let archive = d.join("a.tar.zst");
        std::fs::write(&archive, zstd::encode_all(&tar[..], 1).unwrap()).unwrap();
        let (ours, elans) = (d.join("ours"), d.join("elans"));
        let u = unpack_archive(&archive, &ours, "top").unwrap();
        assert_eq!(u, unpack_like_elan(&tar[..], &elans, "top").unwrap());
        for dir in [ours, elans] {
            let to = std::fs::read_link(dir.join("bin/cadical")).unwrap();
            assert_eq!(to, Path::new("lean"));
        }
        let _ = std::fs::remove_dir_all(d);
    }

    /// spec 035 FR19: names follow spec 035's archives and elan's toolchain directories.
    #[test]
    fn names_follow_releases_and_elan() {
        assert_eq!(
            stem("v4.37.0-slean.1.0.0", "linux"),
            "slean-4.37.0-slean.1.0.0-linux"
        );
        assert_eq!(
            toolchain_dir_name("vjeux/slean", "v4.37.0-slean.1.0.0"),
            "vjeux--slean---v4.37.0-slean.1.0.0"
        );
        let sums = "ab12  slean-4.37.0-slean.1.0.0-linux.tar.zst\ncd34  other\n";
        assert_eq!(
            sums_entry(sums, "slean-4.37.0-slean.1.0.0-linux.tar.zst").as_deref(),
            Some("ab12")
        );
        assert_eq!(sums_entry(sums, "missing"), None);
    }

    /// spec 035 FR3, FR9: `platform_for` maps all five release architectures to elan's target names.
    #[test]
    fn platform_for_names_all_five_release_architectures() {
        assert_eq!(platform_for("linux", "x86_64"), Some("linux"));
        assert_eq!(platform_for("linux", "aarch64"), Some("linux_aarch64"));
        assert_eq!(platform_for("macos", "aarch64"), Some("darwin_aarch64"));
        assert_eq!(platform_for("macos", "x86_64"), Some("darwin"));
        assert_eq!(platform_for("windows", "x86_64"), Some("windows"));
        assert_eq!(platform_for("linux", "riscv64"), None);
        assert_eq!(
            platform(),
            platform_for(std::env::consts::OS, std::env::consts::ARCH)
        );
    }
}
