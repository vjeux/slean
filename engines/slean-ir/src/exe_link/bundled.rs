//! spec 035 FR48: the libraries that stock Lean's toolchains ship and name in every link: OpenSSL, GMP and libuv. slean's don't, so C code that calls one
//! asks for the host's. Where a link fails for want of one, or `lean` can't load what was linked without one, here's what helps: the argument, and
//! what to install where the host has none.

use super::{Loaded, lean_lib_dir, lib_dirs, link_inputs, symbols};
use crate::code::FxMap;
use slean_base::install::Tool;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// A library that stock Lean ships.
struct Bundled {
    name: &'static str,
    /// The names that `-l` has for its parts. What the first one has needs the others too.
    parts: &'static [&'static str],
    /// The files with these parts that a program on Linux loads. A host can have them without what a link needs, which other packages have.
    loaded: &'static [&'static str],
    /// The words that names of its parts begin with, up to a `_`: what they look like where the host has no such library to ask.
    words: &'static [&'static [&'static str]],
    /// What installs it.
    tool: Tool,
}

const ALL: [Bundled; 3] = [
    Bundled {
        name: "OpenSSL",
        parts: &["ssl", "crypto"],
        loaded: &["libssl.so.3", "libcrypto.so.3"],
        words: &[
            &["SSL", "SSLv3", "TLS", "TLSv1", "DTLS", "DTLSv1"],
            &[
                "AES", "ASN1", "BIO", "BN", "CMAC", "CMS", "CRYPTO", "ECDH", "ECDSA", "EVP",
                "HMAC", "MD5", "OPENSSL", "OSSL", "OpenSSL", "PEM", "PKCS12", "PKCS7", "RAND",
                "RSA", "SHA1", "SHA224", "SHA256", "SHA384", "SHA512", "X509", "X509V3", "d2i",
                "i2d",
            ],
        ],
        tool: Tool::OpenSsl,
    },
    Bundled {
        name: "GMP",
        parts: &["gmp"],
        loaded: &["libgmp.so.10"],
        words: &[&["__gmpz", "__gmpn", "__gmpq", "__gmpf", "__gmp"]],
        tool: Tool::Gmp,
    },
    Bundled {
        name: "libuv",
        parts: &["uv"],
        loaded: &["libuv.so.1"],
        words: &[&["uv"]],
        tool: Tool::Libuv,
    },
];

impl Bundled {
    /// That this host has nothing to link with it, and what installs that.
    fn is_not_installed(&self) -> String {
        let by = match cfg!(windows) {
            true => "Install them, and name their directory to the linker, too: `-L<directory>`"
                .to_string(),
            false => format!("Install them: {}", slean_base::install::how(&[self.tool])),
        };
        format!(
            "{}'s files for linking aren't installed on this machine. {by}",
            self.name
        )
    }

    /// Whether `name` looks like one of its part's at `at`.
    fn looks_like(&self, at: usize, name: &str) -> bool {
        let word = name.split_once('_').map_or(name, |(word, _)| word);
        let words = self.words.get(at).copied().unwrap_or_default();
        // (GMP's begin with `_`)
        let is_its = |w: &&str| *w == word || w.starts_with("__") && name.starts_with(*w);
        words.iter().any(is_its)
    }
}

/// Where Homebrew puts libraries. A Mac's compiler looks in none of these but the last by itself.
const HOMEBREWS: &[&str] = if cfg!(target_vendor = "apple") {
    &[
        "/opt/homebrew/opt/openssl@3/lib",
        "/usr/local/opt/openssl@3/lib",
        "/opt/homebrew/lib",
        "/usr/local/lib",
    ]
} else {
    &[]
};

/// Who runs the command, and so where an argument for the linker goes.
#[derive(Clone, Copy)]
pub enum Asked<'a> {
    /// Lake, for this file of a package's, where one knows it: into the package's lakefile.
    ByLake(Option<&'a Path>),
    /// Somebody, `leanc` by hand.
    ByHand,
}

/// The host's compiler and what a link by it says of where libraries are. What it has found and read is kept: each name that no file of the link
/// has, one of the C library's as well, is looked for in every library.
struct Linker<'a> {
    cc: &'a str,
    args: &'a [String],
    dirs: Vec<PathBuf>,
    found: RefCell<FxMap<String, Option<PathBuf>>>,
    names: RefCell<FxMap<PathBuf, Option<Rc<BTreeSet<String>>>>>,
}

/// A part of a [`Bundled`] on this host.
enum Host {
    /// A link finds it: in this file, if one knows which, and where it's told of this directory of Homebrew's.
    Has(Option<PathBuf>, Option<&'static str>),
    /// None does. This one has it for programs alone.
    Lacks(Option<PathBuf>),
}

impl<'a> Linker<'a> {
    fn new(cc: &'a str, args: &'a [String], dirs: Vec<PathBuf>) -> Linker<'a> {
        let (found, names) = Default::default();
        Linker {
            cc,
            args,
            dirs,
            found,
            names,
        }
    }

    /// The file of the library `name`, which `-l` gives. (An error where the compiler can't be asked: then the link had its own.)
    fn file(&self, name: &str) -> Option<PathBuf> {
        let files = [
            format!("lib{name}{}", std::env::consts::DLL_SUFFIX),
            format!("lib{name}.dll.a"),
            format!("lib{name}.a"),
        ];
        files.iter().find_map(|f| self.found(f))
    }

    /// The part at `at` of `library`.
    fn part(&self, library: &Bundled, at: usize) -> Host {
        let part = library.parts[at];
        let file = self.file(part);
        // (a linker looks in more places than its compiler knows of)
        let is_found = || {
            let probe = super::Made::new()?;
            let way = format!("-l{part}");
            super::owed::links(self.cc, self.args, "main", &[&way], &probe.0.join("a.so"))
        };
        if file.is_some() || cfg!(target_os = "linux") && is_found().unwrap_or(false) {
            return Host::Has(file, None);
        }
        let there = |dir: &&'static str| {
            let file = Path::new(*dir).join(format!("lib{part}{}", std::env::consts::DLL_SUFFIX));
            file.is_file().then(|| Host::Has(Some(file), Some(dir)))
        };
        let loaded = || {
            let on_linux = cfg!(target_os = "linux");
            on_linux.then(|| self.found(library.loaded[at])).flatten()
        };
        let there = HOMEBREWS.iter().find_map(there);
        there.unwrap_or_else(|| Host::Lacks(loaded()))
    }

    /// The file `name`, where the compiler finds it.
    fn found(&self, name: &str) -> Option<PathBuf> {
        let mut found = self.found.borrow_mut();
        let ask = || super::found(self.cc, &self.dirs, name).ok().flatten();
        found.entry(name.to_string()).or_insert_with(ask).clone()
    }

    /// The names that the library `file` has. `None` where nothing shows them: a script of the linker's.
    fn names(&self, file: &Path) -> Option<Rc<BTreeSet<String>>> {
        let mut names = self.names.borrow_mut();
        let read = || match super::load(file) {
            Loaded::Shared(unit, _) | Loaded::Object(unit) => Some(Rc::new(unit.defined)),
            Loaded::Archive(members) => {
                let all = members.into_iter().flat_map(|m| m.defined);
                Some(Rc::new(all.collect()))
            }
            Loaded::Other => None,
        };
        names.entry(file.to_path_buf()).or_insert_with(read).clone()
    }

    /// Whether the library `file` has `name`, if that can be told.
    fn has(&self, file: &Path, name: &str) -> Option<bool> {
        Some(self.names(file)?.contains(name))
    }

    /// Those of the names `asked` for by the shared library `file` that it finds in none of the libraries that it loads. Nothing where one of
    /// these can't be read.
    fn not_found_by(&self, file: &Path, asked: &BTreeSet<String>) -> BTreeSet<String> {
        let mut asked = asked.clone();
        let (mut left, mut seen) = (super::loads(file).0, BTreeSet::new());
        while let Some(name) = left.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let found = self.found(&name);
            let Some((file, names)) = found
                .and_then(|f| Some((self.names(&f)?, f)))
                .map(|(n, f)| (f, n))
            else {
                return BTreeSet::new();
            };
            asked.retain(|name| !names.contains(name));
            left.extend(super::loads(&file).0);
        }
        asked
    }
}

/// What helps where nothing defines `missing`, though `named` were asked for by `-l`, for a link by `linker`. `None` where none of these names is of a
/// library that stock Lean ships, or that one was asked for and is there.
fn helps<'a>(
    linker: &Linker<'_>,
    named: &[String],
    missing: impl Iterator<Item = &'a str> + Clone,
    asked: Asked<'_>,
) -> Option<String> {
    let is_named = |part: &str| {
        let file = format!("{part}.");
        let mut named = named.iter().map(|l| l.trim_start_matches(":lib"));
        named.any(|l| l == part || l.starts_with(&file))
    };
    let (mut of, mut args, mut absent) = (Vec::new(), Vec::<String>::new(), Vec::new());
    for library in &ALL {
        let parts = 0..library.parts.len();
        let hosts: Vec<Host> = parts.map(|at| linker.part(library, at)).collect();
        // Asked for, and not there: the linker says that, and no name is needed.
        let mut parts = library.parts.iter().zip(&hosts);
        let not_there = |(part, host): &(&&str, &Host)| {
            matches!(host, Host::Lacks(_)) && named.iter().any(|l| l == **part)
        };
        if let Some((part, _)) = parts.find(not_there) {
            return Some(format!("`-l{part}`: {}", library.is_not_installed()));
        }
        // (which part a name is of, and whether the host's own says so)
        let part = |name: &str| {
            (0..hosts.len()).find_map(|at| {
                let host = match hosts.get(at) {
                    Some(Host::Has(Some(file), _) | Host::Lacks(Some(file))) => {
                        linker.has(file, name)
                    }
                    _ => None,
                };
                let is_its = host.unwrap_or_else(|| library.looks_like(at, name));
                is_its.then_some((at, host.is_some()))
            })
        };
        let of_it = missing.clone().filter_map(|name| Some((part(name)?, name)));
        let first = of_it.min_by_key(|((at, _), name)| (*at, *name));
        let Some(((from, is_sure), name)) = first else {
            continue;
        };
        let needed = library.parts.iter().zip(&hosts).skip(from);
        let lacking: Vec<_> = needed.filter(|(part, _)| !is_named(part)).collect();
        if lacking.is_empty() {
            continue;
        }
        let is = if is_sure { "is" } else { "looks like" };
        of.push(format!("`{name}` {is} part of {}", library.name));
        if lacking
            .iter()
            .any(|(_, host)| matches!(host, Host::Lacks(_)))
        {
            absent.push(library.is_not_installed());
        }
        for (part, host) in lacking {
            let dir = match host {
                Host::Has(_, Some(dir)) => Some(format!("-L{dir}")),
                _ => None,
            };
            args.extend(dir.filter(|dir| !args.contains(dir)));
            args.push(format!("-l{part}"));
        }
    }
    if of.is_empty() {
        return None;
    }
    let what = match absent[..] {
        [] => "To use the one installed on your machine, ".to_string(),
        _ => format!("{}. Then ", absent.join(". ")),
    };
    let (of, to_add) = (of.join(", "), asked.to_add(&args));
    Some(format!("{of}, which slean doesn't ship. {what}{to_add}"))
}

impl Asked<'_> {
    /// Where `args` go.
    fn to_add(self, args: &[String]) -> String {
        let Asked::ByLake(file) = self else {
            return format!("add this to the command: `{}`", args.join(" "));
        };
        let args: Vec<String> = args.iter().map(|a| format!("{a:?}")).collect();
        let args = args.join(", ");
        // The package's own directory is the first above its file that has a lakefile. (Where it has two, Lake reads this one first.)
        let config = |dir: &Path| {
            ["lakefile.lean", "lakefile.toml"]
                .into_iter()
                .find(|f| dir.join(f).is_file())
        };
        let file = file.map(|f| std::path::absolute(f).unwrap_or_else(|_| f.to_path_buf()));
        let mut above = file.iter().flat_map(|f| f.ancestors().skip(1));
        let config = above.find_map(|dir| Some((dir, config(dir)?)));
        let line = match config {
            Some((_, "lakefile.toml")) => format!("moreLinkArgs = [{args}]"),
            _ => format!("moreLinkArgs := #[{args}]"),
        };
        let to = match config {
            Some((dir, name @ "lakefile.toml")) => {
                format!("at the top of {}", dir.join(name).display())
            }
            Some((dir, name)) => format!("to `package` in {}", dir.join(name).display()),
            None => "to your lakefile".to_string(),
        };
        format!("add this {to}: `{line}`")
    }
}

/// What helps where the command `args` of the C compiler `cc` doesn't end well, if it's a link. (Its files are read here, and only then.)
pub(super) fn of_a_link(cc: &str, args: &[String], asked: Asked<'_>) -> Option<String> {
    let args = super::driver::expanded(args);
    let command = super::Command::read(&args);
    let is_a_program = command.links_a_program();
    if !is_a_program && !command.links_a_library() {
        return None;
    }
    let link = link_inputs(&args, &lean_lib_dir(&args)?, is_a_program);
    let loaded = link.load();
    let all = symbols(&link, &loaded);
    let linker = Linker::new(cc, &args, lib_dirs(&args));
    // (what the link has of the system's libraries wasn't read: another one than Lean's can have the names. Lean's own are in Lean's libraries.)
    let others: Vec<PathBuf> = link
        .libraries
        .iter()
        .filter_map(|l| linker.file(l))
        .collect();
    let is_there = |name: &&str| {
        name.starts_with("l_") || others.iter().any(|f| linker.has(f, name) == Some(true))
    };
    // (of a program the linker says it, too, where a shared library lacks a name)
    let named = link.inputs.iter().zip(&loaded).filter(|_| is_a_program);
    let of_libraries: Vec<_> = named
        .filter_map(|(i, l)| match l {
            Loaded::Shared(unit, _) => Some(linker.not_found_by(&i.path, &unit.undefined)),
            _ => None,
        })
        .collect();
    let missing = all.undefined.iter().chain(of_libraries.iter().flatten());
    let missing: Vec<&str> = missing
        .filter(|n| !all.defined.contains(*n))
        .map(String::as_str)
        .filter(|n| !is_there(n))
        .collect();
    helps(&linker, &link.libraries, missing.into_iter(), asked)
}

/// What helps where a process ended and `said` why: the system's loader didn't find a name that a library calls. A library of a package's is linked
/// without a word where nothing defines a name. `cc`: the C compiler that links those of this host.
pub fn of_a_load(cc: &str, said: &str) -> Option<String> {
    /// The loaders' words before the name: glibc's, and those of macOS.
    const WORDS: [&str; 4] = [
        "undefined symbol: ",
        "symbol not found in flat namespace ",
        "Symbol not found: ",
        "missing symbol called ",
    ];
    let is_name = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let (line, after) = said.lines().find_map(|line| {
        let after = WORDS.iter().find_map(|w| Some(line.split_once(w)?.1))?;
        Some((line, after))
    })?;
    let name = after.trim_start_matches(|c| !is_name(c));
    let name = name.split(|c| !is_name(c)).next()?;
    // (a Mach-O symbol has an underscore before C's name)
    let name = match cfg!(target_vendor = "apple") {
        true => name.strip_prefix('_').unwrap_or(name),
        false => name,
    };
    // The library that lacks it, by its file, where the line has it.
    let words = line
        .split([' ', ',', '\'', '(', ')'])
        .map(|w| w.trim_end_matches(':'));
    let is_a_library = |w: &&str| w.ends_with(std::env::consts::DLL_SUFFIX) && w.contains('/');
    let library = words.filter(is_a_library).next_back().map(Path::new);
    let linker = Linker::new(cc, &[], Vec::new());
    // (one that it's linked with is no help)
    let linked = library.map(|l| super::loads(l).0).unwrap_or_default();
    let linked: Vec<String> = linked.iter().map(|l| format!(":{l}")).collect();
    helps(
        &linker,
        &linked,
        std::iter::once(name),
        Asked::ByLake(library),
    )
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use crate::exe_link::Made;
    use std::process::Command;

    /// A directory with libraries as a host has them, and a compiler that finds these alone.
    struct AHost(Made);

    impl AHost {
        /// With shared libraries of these names, each with these functions.
        fn with(libraries: &[(&str, &[&str])]) -> AHost {
            let host = AHost(Made::new().unwrap());
            for (name, functions) in libraries {
                let all = functions.iter().map(|f| format!("void {f}(void) {{}}\n"));
                std::fs::write(host.at("source.c"), all.collect::<String>()).unwrap();
                let made = Command::new("cc")
                    .args(["-shared", "-fPIC", "-nostdlib", "-o"])
                    .args([host.at(&format!("lib{name}.so")), host.at("source.c")])
                    .status();
                assert!(made.unwrap().success());
            }
            // (a link by it finds what's there, and nothing else)
            host.write(
                "cc",
                "#!/bin/sh\ncd \"$(dirname \"$0\")\"\nn=${1#-print-file-name=}\n\
                 if [ \"$n\" = \"$1\" ]; then for a; do l=$a; done; [ -f \"lib${l#-l}.so\" ]; exit; fi\n\
                 [ -f \"$n\" ] && n=\"$PWD/$n\"\necho \"$n\"\n",
            );
            let made = Command::new("chmod").args(["+x", &host.at("cc")]).status();
            assert!(made.unwrap().success());
            host
        }

        fn at(&self, name: &str) -> String {
            self.0.0.join(name).display().to_string()
        }

        fn write(&self, name: &str, text: &str) {
            let at = self.0.0.join(name);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, text).unwrap();
        }

        fn says(&self, missing: &[&str], named: &[&str], asked: Asked<'_>) -> Option<String> {
            let named: Vec<String> = named.iter().map(|l| l.to_string()).collect();
            let cc = self.at("cc");
            let linker = Linker::new(&cc, &[], Vec::new());
            helps(&linker, &named, missing.iter().copied(), asked)
        }
    }

    const SSL: (&str, &[&str]) = ("ssl", &["SSL_new", "TLS_client_method"]);
    const CRYPTO: (&str, &[&str]) = ("crypto", &["SHA256", "EVP_KDF_fetch", "a2i_IPADDRESS"]);

    /// spec 035 FR48: which library a missing name is of, by what the host's own has, and what to add where. (Worked out by hand.)
    #[test]
    fn a_missing_name_says_which_library_to_ask_for() {
        let host = AHost::with(&[SSL, CRYPTO, ("gmp", &["__gmpz_init"])]);
        let by_hand = |missing: &[&str], named: &[&str]| host.says(missing, named, Asked::ByHand);
        let says = |name: &str, of: &str, args: &str| {
            Some(format!(
                "`{name}` is part of {of}, which slean doesn't ship. To use the one installed on your machine, add this to the command: `{args}`"
            ))
        };
        let openssl = |name: &str, args: &str| says(name, "OpenSSL", args);
        assert_eq!(by_hand(&["SHA256"], &[]), openssl("SHA256", "-lcrypto"));
        assert_eq!(
            by_hand(&["SSL_new"], &[]),
            openssl("SSL_new", "-lssl -lcrypto")
        );
        // (the first part that a name is of, whatever the order)
        let both = openssl("SSL_new", "-lssl -lcrypto");
        assert_eq!(by_hand(&["EVP_KDF_fetch", "SSL_new"], &[]), both);
        assert_eq!(
            by_hand(&["SHA256"], &["ssl"]),
            openssl("SHA256", "-lcrypto")
        );
        assert_eq!(
            by_hand(&["__gmpz_init"], &[]),
            says("__gmpz_init", "GMP", "-lgmp")
        );
        // (known by the host's library alone)
        assert!(by_hand(&["a2i_IPADDRESS"], &[]).is_some());
        // A name of the project's own, a function that this host's library doesn't have, and one that's asked for already.
        for name in ["SSL_helper", "SHA256_of_mine", "uvulate", "helper", "RSA"] {
            assert_eq!(by_hand(&[name], &[]), None, "{name}");
        }
        assert_eq!(by_hand(&["SHA256"], &["crypto"]), None);
        let two = by_hand(&["SHA256", "__gmpz_init"], &[]).expect("both");
        let of =
            "`SHA256` is part of OpenSSL, `__gmpz_init` is part of GMP, which slean doesn't ship. ";
        assert!(two.starts_with(of), "{two}");
        assert!(two.ends_with("`-lcrypto -lgmp`"), "{two}");
    }

    /// spec 035 FR48: where the host has none, what installs it: also where the link asks for it already. (Then nobody has the names: these only look
    /// like the library's.)
    #[test]
    fn a_library_that_isn_t_there_is_to_be_installed() {
        let host = AHost::with(&[]);
        let by_hand = |missing: &[&str], named: &[&str]| host.says(missing, named, Asked::ByHand);
        let openssl = format!(
            "OpenSSL's files for linking aren't installed on this machine. Install them: {}",
            slean_base::install::how(&[Tool::OpenSsl])
        );
        let says = by_hand(&["SHA256"], &[]).expect("what helps");
        let sha256 = format!(
            "`SHA256` looks like part of OpenSSL, which slean doesn't ship. {openssl}. Then add this to the command: `-lcrypto`"
        );
        assert_eq!(says, sha256);
        for (name, library) in [
            ("uv_loop_init", "uv"),
            ("__gmpz_init", "gmp"),
            ("SSL_new", "ssl -lcrypto"),
        ] {
            let says = by_hand(&[name], &[]).expect("what helps");
            assert!(says.ends_with(&format!("`-l{library}`")), "{says}");
        }
        assert_eq!(
            by_hand(&[], &["ssl", "crypto"]),
            Some(format!("`-lssl`: {openssl}"))
        );
        // (by its file's name: the linker has that one)
        assert_eq!(by_hand(&[], &[":libssl.so.3"]), None);
        for name in ["helper", "main", "SHA", "uvulate", "sha256_init"] {
            assert_eq!(by_hand(&[name], &[]), None, "{name}");
        }
    }

    /// spec 035 FR48: a host can have a library for programs alone, without what a link needs: that one says which names it has, too.
    #[test]
    fn a_library_for_programs_alone_says_what_it_has() {
        let host = AHost::with(&[("uv", &["uv_version"])]);
        std::fs::rename(host.at("libuv.so"), host.at("libuv.so.1")).unwrap();
        let by_hand = |missing: &str| host.says(&[missing], &[], Asked::ByHand);
        let says = by_hand("uv_version").expect("what helps");
        let begins = "`uv_version` is part of libuv, which slean doesn't ship. libuv's files for linking aren't installed on this machine. ";
        assert!(says.starts_with(begins), "{says}");
        assert_eq!(by_hand("uv_mine"), None);
    }

    /// spec 035 FR48: a library in a directory that `LIBRARY_PATH` names says which names it has, by a compiler that doesn't tell of it, too (this one, as clang).
    #[test]
    fn a_library_where_library_path_says_is_asked_what_it_has() {
        let (host, elsewhere) = (AHost::with(&[]), AHost::with(&[("uv", &["uv_version"])]));
        let by_hand = |missing: &str| {
            let says = host.says(&[missing], &[], Asked::ByHand);
            says.unwrap_or_default()
        };
        let with = |dirs: String, f: &dyn Fn()| {
            slean_base::env::telling("LIBRARY_PATH", Box::leak(dirs.into_boxed_str()), f);
        };
        // (set to nothing is as not set: the current directory isn't meant)
        with(String::new(), &|| {
            let says = by_hand("uv_version");
            assert!(
                says.starts_with("`uv_version` looks like part of libuv, "),
                "{says}"
            );
        });
        with(format!("{}:{}", host.at("none"), elsewhere.at("")), &|| {
            let says = by_hand("uv_version");
            let is = "`uv_version` is part of libuv, which slean doesn't ship. To use the one installed on your machine, ";
            assert!(says.starts_with(is), "{says}");
            assert_eq!(by_hand("uv_mine"), "");
        });
    }

    /// spec 035 FR48: a library is looked for and read once, however many names no file of a link has. (Until Dec 26, 2026 each of them read
    /// each library again: a link of Veil's said nothing for 178 s.)
    #[test]
    fn a_library_is_read_once_for_all_that_a_link_lacks() {
        let host = AHost::with(&[CRYPTO]);
        let cc = host.at("cc");
        let linker = Linker::new(&cc, &[], Vec::new());
        let file = linker.file("crypto").expect("the host's");
        assert_eq!(linker.has(&file, "SHA256"), Some(true));
        std::fs::remove_file(&file).unwrap();
        assert_eq!(linker.file("crypto").as_ref(), Some(&file));
        assert_eq!(linker.has(&file, "EVP_KDF_fetch"), Some(true));
        assert_eq!(linker.has(&file, "helper"), Some(false));
    }

    /// spec 035 FR48: what a program's shared library asks for and finds in none of those that it loads, a link of the program lacks, too.
    #[test]
    fn a_shared_library_s_missing_name_is_named() {
        let host = AHost::with(&[CRYPTO]);
        let shared = |name: &str, c: &str, with: &[&str]| {
            host.write("source.c", c);
            let library = host.at(&format!("lib{name}.so"));
            let made = Command::new("cc")
                .args(["-shared", "-fPIC", "-nostdlib", "-o", &library])
                .arg(host.at("source.c"))
                .args(with)
                .status();
            assert!(made.unwrap().success());
            library
        };
        let calls = "int SHA256(void); int f(void) { return SHA256(); }";
        // (a link of slean's has its library in this directory)
        host.write(&format!("t/lib/lean/{}", super::super::SHARED), "");
        let (lib, at) = (host.at("t/lib/lean"), format!("-L{}", host.at("")));
        let says = |library: &str| {
            let command = ["-o", "p", library, "-L", &lib, "-lInit"];
            let command: Vec<String> = command.iter().map(|a| a.to_string()).collect();
            of_a_link(&host.at("cc"), &command, Asked::ByHand)
        };
        let said = says(&shared("without", calls, &[])).expect("what helps");
        assert!(said.starts_with("`SHA256` is part of OpenSSL"), "{said}");
        assert_eq!(says(&shared("with", calls, &[&at, "-lcrypto"])), None);
        let of_mine = "int helper(void); int f(void) { return helper(); }";
        assert_eq!(says(&shared("mine", of_mine, &[])), None);
    }

    /// spec 035 FR48: what a link lacks is read of its objects, whatever words a system's linker has for it: of a Mac's, whose names of C's have
    /// an underscore before them, and of one of Windows's.
    #[test]
    fn a_missing_name_is_read_of_each_system_s_objects() {
        use cranelift_object::object::write::{Object, Symbol, SymbolSection};
        use cranelift_object::object::{Architecture, BinaryFormat, Endianness};
        use cranelift_object::object::{SymbolFlags, SymbolKind, SymbolScope};
        for (format, architecture) in [
            (BinaryFormat::MachO, Architecture::Aarch64),
            (BinaryFormat::MachO, Architecture::X86_64),
            (BinaryFormat::Coff, Architecture::X86_64),
            (BinaryFormat::Elf, Architecture::X86_64),
        ] {
            let host = AHost::with(&[SSL, CRYPTO]);
            let mut object = Object::new(format, architecture, Endianness::Little);
            // (the underscore of a Mac's names is the writer's)
            for name in ["SHA256", "helper"] {
                object.add_symbol(Symbol {
                    name: name.as_bytes().to_vec(),
                    value: 0,
                    size: 0,
                    kind: SymbolKind::Text,
                    scope: SymbolScope::Unknown,
                    weak: false,
                    section: SymbolSection::Undefined,
                    flags: SymbolFlags::None,
                });
            }
            let file = host.at("calls.o");
            std::fs::write(&file, object.write().unwrap()).unwrap();
            let super::super::Loaded::Object(unit) = super::super::load(Path::new(&file)) else {
                panic!("{format:?}: no object");
            };
            let missing: Vec<&str> = unit.undefined.iter().map(String::as_str).collect();
            assert_eq!(missing, ["SHA256", "helper"], "{format:?}");
            let says = host.says(&missing, &[], Asked::ByHand).unwrap_or_default();
            assert!(
                says.starts_with("`SHA256` is part of OpenSSL, "),
                "{format:?}: {says}"
            );
        }
    }

    /// spec 035 FR48: the line is one for the lakefile that the package has, of its own directory.
    #[test]
    fn the_line_is_for_the_package_s_lakefile() {
        let host = AHost::with(&[SSL, CRYPTO]);
        for (package, file, to, line) in [
            (
                "a",
                "lakefile.lean",
                "add this to `package` in",
                "moreLinkArgs := #[\"-lssl\", \"-lcrypto\"]",
            ),
            (
                "a/.lake/packages/b",
                "lakefile.toml",
                "add this at the top of",
                "moreLinkArgs = [\"-lssl\", \"-lcrypto\"]",
            ),
        ] {
            host.write(&format!("{package}/{file}"), "");
            let made = host.at(&format!("{package}/.lake/build/bin/p"));
            let says = host.says(&["SSL_new"], &[], Asked::ByLake(Some(Path::new(&made))));
            let at = host.at(&format!("{package}/{file}"));
            let says = says.expect("what helps");
            assert!(says.ends_with(&format!(" {to} {at}: `{line}`")), "{says}");
        }
    }

    /// spec 035 FR48: the words of the system's loader where a library lacks a name.
    #[test]
    fn a_library_that_can_t_be_loaded_says_what_it_lacks() {
        let host = AHost::with(&[SSL, CRYPTO]);
        host.write("p/lakefile.lean", "");
        let library = host.at("p/.lake/build/lib/libp_Hash.so");
        for (said, names_its_file) in [
            (
                format!("/t/bin/lean: symbol lookup error: {library}: undefined symbol: SHA256"),
                true,
            ),
            (
                format!(
                    "a line before\n{library}: undefined symbol: SHA256, version OPENSSL_3.0.0\nand one after"
                ),
                true,
            ),
            ("lean: undefined symbol: SHA256".to_string(), false),
        ] {
            let says = of_a_load(&host.at("cc"), &said).expect("what helps");
            assert!(
                says.ends_with("`moreLinkArgs := #[\"-lcrypto\"]`"),
                "{says}"
            );
            assert_eq!(says.contains("p/lakefile.lean"), names_its_file, "{says}");
        }
        let of_the_project =
            format!("lean: symbol lookup error: {library}: undefined symbol: helper");
        assert_eq!(of_a_load(&host.at("cc"), &of_the_project), None);
        assert_eq!(of_a_load(&host.at("cc"), "nothing of the kind"), None);
        // (one that's linked with it already: the same line again would be no help)
        host.write("source.c", "int f(void) { return 7; }");
        let linked = host.at("libp_Linked.so");
        let made = Command::new("cc")
            .args([
                "-shared",
                "-fPIC",
                "-nostdlib",
                "-Wl,--no-as-needed",
                "-o",
                &linked,
            ])
            .args([
                host.at("source.c"),
                format!("-L{}", host.at("")),
                "-lcrypto".to_string(),
            ])
            .status();
        assert!(made.unwrap().success());
        let said = format!("lean: symbol lookup error: {linked}: undefined symbol: SHA256");
        assert_eq!(of_a_load(&host.at("cc"), &said), None);
    }
}
