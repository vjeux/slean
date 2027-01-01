//! A module's files (spec 017 FR45, FR54): they lie where its name says, a directory for each of its parts and the last one
//! the file's own name, as Lean's `modToFilePath` has it. The module `` `Fc.Arxiv.«2607.27197» `` is `Fc/Arxiv/2607.27197.olean`,
//! and that file is of no other module.

use crate::names::{Name, Part as NamePart};
use crate::part::Part;
use std::ffi::OsString;
use std::path::{Path, PathBuf};

/// The module whose file, relative to its search-path directory and without its extension, is `rel` (`Fc/Arxiv/2607.27197`).
pub fn of_path(rel: &Path) -> Option<Name> {
    let parts: Option<Vec<NamePart<'_>>> = rel
        .iter()
        .map(|c| Some(NamePart::Str(c.to_str()?)))
        .collect();
    let name: Name = parts?.into_iter().collect();
    (!name.is_anonymous()).then_some(name)
}

/// The files of `module` relative to their search-path directory, without an extension ([`of_path`]'s inverse, with `/` on every
/// platform): `Fc/Arxiv/2607.27197`.
pub fn stem(module: &Name) -> String {
    let parts: Vec<String> = module.parts().map(|part| part.to_string()).collect();
    parts.join("/")
}

/// The file `part` of `module` under `dir`.
pub fn path(dir: &Path, module: &Name, part: Part) -> PathBuf {
    let mut stem = dir.to_path_buf();
    stem.extend(module.parts().map(file_name));
    part.at(stem)
}

/// What the file, or the directory, is called that a part of a module's name says.
pub fn file_name(part: NamePart<'_>) -> OsString {
    #[cfg(unix)]
    if let Some(bytes) = part.as_bytes() {
        return <std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(bytes).to_owned();
    }
    // (Lean asks libuv whether a module's file is there. A name that it can't read is no file's, and neither is one with a zero in it.)
    #[cfg(windows)]
    if let Some(bytes) = part.as_bytes().filter(|b| std::str::from_utf8(b).is_err()) {
        let units = crate::utf8::wtf8(bytes).unwrap_or_else(|| vec![0]);
        return std::os::windows::ffi::OsStringExt::from_wide(&units);
    }
    part.to_string().into()
}

/// `module` as its files say it ([`of_path`]): each part a text, a number too, for `A.1` and `A.«1»` have the same files, and with the hash that these parts make, whatever
/// the name's object holds ([`Name::holding`]), for that says nothing of a file. The modules of a pack, which stands for files, are called so.
pub fn of_files(module: &Name) -> Name {
    if !module.parts().any(NamePart::is_number) {
        return module.parts().collect();
    }
    let text = |part: NamePart<'_>| part.is_number().then(|| part.to_string());
    let texts: Vec<Option<String>> = module.parts().map(text).collect();
    let numbers = texts.iter().map(|text| text.as_deref().map(NamePart::Str));
    let parts = module.parts().zip(numbers);
    parts.map(|(part, number)| number.unwrap_or(part)).collect()
}

/// The directory that `module` was looked for in, when `file` is one of its files there ([`path`]'s inverse): as many
/// directories up as its name has parts.
pub fn dir_of<'a>(file: &'a Path, module: &Name) -> Option<&'a Path> {
    file.ancestors().nth(module.parts().len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name;

    /// spec 017 FR45, spec 002 FR45: a module is found by the text of its name, whatever its name's object holds as its hash, and a part that's a number, in whatever form, is its text.
    #[test]
    fn a_module_s_files_know_no_hash() {
        let plain: Name = name!("A.B").into();
        assert_eq!(of_files(&plain), plain);
        assert_eq!(of_files(&plain.clone().holding(42)), plain);
        let text: Name = [NamePart::Str("A"), NamePart::Str("5")]
            .into_iter()
            .collect();
        for number in [NamePart::Num(5), NamePart::Big("+5"), NamePart::Big("+05")] {
            let module: Name = [NamePart::Str("A"), number].into_iter().collect();
            assert_eq!(of_files(&module), text, "{number:?}");
            assert_eq!(of_files(&module.holding(42)), text, "{number:?}");
        }
    }

    /// spec 017 FR45: a module's file is its name's parts as a path with the extension added, a last part with a `.` kept
    /// whole, and gives the name back.
    #[test]
    fn a_module_s_file_keeps_its_last_part_whole() {
        let paper = Name::from(name!("Fc.Arxiv")).with(NamePart::Str("2607.27197"));
        let problem: Name = name!("ErdosProblems.«103»").into();
        let order: Name = name!("Mathlib.Order.Basic").into();
        for (module, file) in [
            (&paper, "Fc/Arxiv/2607.27197"),
            (&problem, "ErdosProblems/103"),
            (&order, "Mathlib/Order/Basic"),
        ] {
            assert_eq!(stem(module), file);
            assert_eq!(of_path(Path::new(file)).as_ref(), Some(module));
        }
        let olean = path(Path::new("lib"), &paper, Part::Olean);
        assert_eq!(olean, Path::new("lib/Fc/Arxiv/2607.27197.olean"));
        assert_eq!(of_path(Path::new("")), None);
    }
}
