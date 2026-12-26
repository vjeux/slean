//! spec 031 FR18, spec 035 FR44, FR48: what a person installs whose machine can't compile or link a package's C and C++ code, and by which
//! command: slean brings no compiler, and stock Lean's brings LLVM's C++ library and three others.

/// What a package's code needs of the machine.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tool {
    Clang,
    /// GNU's compilers, or whatever the system has under the names `cc` and `c++`.
    Gcc,
    /// LLVM's C++ library with its headers (`-stdlib=libc++`).
    Libcxx,
    OpenSsl,
    Gmp,
    Libuv,
}

impl Tool {
    /// The compiler that is called `program`, if it's one.
    pub fn named(program: &str) -> Option<Tool> {
        let name = std::path::Path::new(program).file_name()?.to_str()?;
        match name {
            "cc" | "c++" | "gcc" | "g++" => Some(Tool::Gcc),
            _ => name.starts_with("clang").then_some(Tool::Clang),
        }
    }
}

/// What installs `tools`: this system's own command, or the packages' names on others where it's one that isn't known here.
pub fn how(tools: &[Tool]) -> String {
    let release = crate::observe::read_to_string("/etc/os-release").unwrap_or_default();
    how_on(std::env::consts::OS, &release, tools)
}

/// A family of systems: what `/etc/os-release` calls it, what people do, and the command and the packages for each [`Tool`].
struct Family {
    ids: &'static [&'static str],
    name: &'static str,
    install: &'static str,
    packages: [&'static str; 6],
}

const FAMILIES: [Family; 3] = [
    Family {
        ids: &["debian", "ubuntu"],
        name: "Debian and Ubuntu",
        install: "apt install",
        packages: [
            "clang",
            "g++",
            "libc++-dev libc++abi-dev",
            "libssl-dev",
            "libgmp-dev",
            "libuv1-dev",
        ],
    },
    Family {
        ids: &["fedora"],
        name: "Fedora",
        install: "dnf install",
        packages: [
            "clang",
            "gcc-c++",
            "libcxx-devel libcxxabi-devel",
            "openssl-devel",
            "gmp-devel",
            "libuv-devel",
        ],
    },
    Family {
        ids: &["arch"],
        name: "Arch Linux",
        install: "pacman -S",
        packages: ["clang", "gcc", "libc++", "openssl", "gmp", "libuv"],
    },
];

/// [`how`] on the operating system `os`, `release` its `/etc/os-release`.
fn how_on(os: &str, release: &str, tools: &[Tool]) -> String {
    if os == "macos" {
        // (Apple's tools have the compilers and their C++ library, and none of the others)
        let of_homebrew = |t: &Tool| match t {
            Tool::OpenSsl => Some("openssl@3"),
            Tool::Gmp => Some("gmp"),
            Tool::Libuv => Some("libuv"),
            Tool::Clang | Tool::Gcc | Tool::Libcxx => None,
        };
        let others: Vec<&str> = tools.iter().filter_map(of_homebrew).collect();
        return match others[..] {
            [] => "`xcode-select --install`".into(),
            _ => format!("`brew install {}`", others.join(" ")),
        };
    }
    let value = |key: &str| {
        let of = |l: &str| {
            Some(
                l.strip_prefix(key)?
                    .strip_prefix('=')?
                    .trim_matches('"')
                    .to_string(),
            )
        };
        release.lines().find_map(of).unwrap_or_default()
    };
    let named = format!("{} {}", value("ID"), value("ID_LIKE"));
    let is = |name: &str| named.split_whitespace().any(|n| n == name);
    let packages = |f: &Family| {
        let of = |t: &Tool| f.packages[*t as usize];
        tools.iter().map(of).collect::<Vec<_>>().join(" ")
    };
    // (Fedora's relatives for servers have no package of LLVM's C++ library)
    let known = FAMILIES.iter().find(|f| f.ids.iter().any(|n| is(n)));
    match known.filter(|_| !is("rhel")) {
        Some(f) => format!("`sudo {} {}`", f.install, packages(f)),
        None => {
            let each = |f: &Family| format!("`{}` on {}", packages(f), f.name);
            FAMILIES.iter().map(each).collect::<Vec<_>>().join(", ")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR18: the command is the system's own; on one that isn't known here, the packages' names on the others.
    #[test]
    fn a_lacking_compiler_is_installed_by_the_systems_own_command() {
        let both = [Tool::Clang, Tool::Libcxx];
        let on = |release: &str, tools: &[Tool]| how_on("linux", release, tools);
        let ubuntu =
            "PRETTY_NAME=\"Ubuntu 24.04.3 LTS\"\nNAME=\"Ubuntu\"\nID=ubuntu\nID_LIKE=debian\n";
        for debian in [ubuntu, "ID=debian\n", "ID=pop\nID_LIKE=\"ubuntu debian\"\n"] {
            let said = "`sudo apt install clang libc++-dev libc++abi-dev`";
            assert_eq!(on(debian, &both), said);
        }
        assert_eq!(on(ubuntu, &[Tool::Gcc]), "`sudo apt install g++`");
        let fedora = on("NAME=\"Fedora Linux\"\nID=fedora\n", &both);
        assert_eq!(
            fedora,
            "`sudo dnf install clang libcxx-devel libcxxabi-devel`"
        );
        assert_eq!(on("ID=arch\n", &both), "`sudo pacman -S clang libc++`");
        let others = "`clang libc++-dev libc++abi-dev` on Debian and Ubuntu, `clang libcxx-devel libcxxabi-devel` on Fedora, \
                      `clang libc++` on Arch Linux";
        for unknown in ["ID=\"centos\"\nID_LIKE=\"rhel fedora\"\n", "ID=nixos\n", ""] {
            assert_eq!(on(unknown, &both), others);
        }
        assert_eq!(how_on("macos", "", &both), "`xcode-select --install`");
        let libraries = [Tool::OpenSsl, Tool::Libuv];
        assert_eq!(
            on(ubuntu, &libraries),
            "`sudo apt install libssl-dev libuv1-dev`"
        );
        assert_eq!(on("ID=arch\n", &[Tool::Gmp]), "`sudo pacman -S gmp`");
        assert_eq!(
            how_on("macos", "", &libraries),
            "`brew install openssl@3 libuv`"
        );
    }

    #[test]
    fn a_compiler_is_known_by_its_name() {
        for (name, tool) in [
            ("clang", Some(Tool::Clang)),
            ("/opt/llvm/bin/clang++-18", Some(Tool::Clang)),
            ("cc", Some(Tool::Gcc)),
            ("/usr/bin/g++", Some(Tool::Gcc)),
            ("cmake", None),
            ("", None),
        ] {
            assert_eq!(Tool::named(name), tool, "{name}");
        }
    }
}
