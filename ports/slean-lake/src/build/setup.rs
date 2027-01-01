//! spec 017 FR102: a module's setup on its way to the `lean` or the `leanir` that reads it, where the modules are packs.
//!
//! Stock Lake writes it into a file, which it names in the command (`--setup M.setup.json`) and leaves there. It names every module below this one with its files, so these files of a large
//! project are many times as large as its modules. Here no file has that name. A run in Lake's own process gets the text in memory; one in another process finds it in a file that only this run
//! knows of, and that goes with it. What the log and the trace say of the command is stock Lake's. Only where the command doesn't end well, and somebody may want to run it once more as it's
//! shown, is the file there by its name, until a build makes the module.

#![forbid(unsafe_code)]

use slean_base::observe::mutate;
use slean_base::sync::{Arc, Mutex};
use std::path::{Path, PathBuf};

/// The setup of a module.
pub struct Setup {
    text: Arc<str>,
    /// What the command calls it.
    name: String,
    /// Where it is for another process, once one was to read it.
    file: Mutex<Option<PathBuf>>,
}

impl Setup {
    /// The setup with the text `text`, which a command calls `name`.
    pub(crate) fn new(text: &str, name: &str) -> Setup {
        Setup {
            text: text.into(),
            name: name.to_owned(),
            file: Mutex::new(None),
        }
    }

    pub fn text(&self) -> &Arc<str> {
        &self.text
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// The arguments `args` of a command that reads it, for a process that isn't this one: it's in a file by then, which is there as long as this is.
    pub(crate) fn for_another_process(&self, args: &[String]) -> std::io::Result<Vec<String>> {
        let mut file = self.file.lock().unwrap_or_else(|e| e.into_inner());
        if file.is_none() {
            let new = slean_base::replace::beside(Path::new(&self.name));
            mutate("write", &new);
            // (a part of it goes, and whoever asks next tries again)
            std::fs::write(&new, self.text.as_bytes()).inspect_err(|_| {
                let _ = std::fs::remove_file(&new);
            })?;
            *file = Some(new);
        }
        let at = file.as_ref().map(|file| file.to_string_lossy());
        let named = |arg: &String| match &at {
            Some(at) if *arg == self.name => at.to_string(),
            _ => arg.clone(),
        };
        Ok(args.iter().map(named).collect())
    }

    /// What a process has said that read it in that file (`text`): it speaks of the one that its command names.
    pub(crate) fn said(&self, text: String) -> String {
        let name = |file: &Path| Some(file.file_name()?.to_str()?.to_owned());
        let file = self.file.lock().unwrap_or_else(|e| e.into_inner());
        // (by the name alone, which no other file has: the directory may be written in another way)
        match (file.as_deref().and_then(name), name(Path::new(&self.name))) {
            (Some(its), Some(shown)) if text.contains(&its) => text.replace(&its, &shown),
            _ => text,
        }
    }

    /// The command that reads it hasn't ended well: the file is there as that calls it, for whoever runs it again. (One that can't be written is no more than that.)
    pub(crate) fn stays(&self) {
        let file = Path::new(&self.name);
        mutate("write", file);
        let _ = slean_base::replace::replace_file(file, self.text.as_bytes());
    }
}

impl Drop for Setup {
    fn drop(&mut self) {
        let file = self.file.get_mut().unwrap_or_else(|e| e.into_inner());
        let _ = file.take().map(std::fs::remove_file);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 017 FR102: there's a file for another process alone, one for all that read it, which nobody takes for the module's own; and none once the setup is gone. Where the command
    /// didn't end well, the file that it names is there.
    #[test]
    fn a_setup_is_in_a_file_for_another_process_alone() {
        let dir = std::env::temp_dir().join(format!("slean-setup-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let files = || {
            let all = std::fs::read_dir(&dir).unwrap();
            all.map(|f| f.unwrap().path()).collect::<Vec<_>>()
        };
        let name = dir.join("M.setup.json").to_str().unwrap().to_owned();
        let setup = || Setup::new("{}\n", &name);
        let args = ["M.lean", "--setup", &name, "--json"].map(String::from);
        let one = setup();
        assert_eq!((&**one.text(), one.name()), ("{}\n", &*name));
        assert_eq!(one.said(name.clone()), name);
        assert!(files().is_empty());
        let first = one.for_another_process(&args).unwrap();
        assert_eq!(files(), [PathBuf::from(&first[2])]);
        assert_eq!(std::fs::read(&first[2]).unwrap(), b"{}\n");
        let its = files()[0].file_name().unwrap().to_str().unwrap().to_owned();
        assert!(slean_pack::made_of::is_in_the_making(&its));
        assert_eq!([&first[..2], &first[3..]], [&args[..2], &args[3..]]);
        assert_eq!(one.for_another_process(&args).unwrap(), first);
        assert_eq!(files().len(), 1);
        let says = |file: &str| format!("{file}: no name, and {:?} again", file);
        assert_eq!(one.said(says(&first[2])), says(&name));
        drop(one);
        assert!(files().is_empty());
        setup().stays();
        assert_eq!(files(), [PathBuf::from(&name)]);
        std::fs::remove_dir_all(&dir).unwrap();
        // (where none can be written, nobody is told of one, however often he asks)
        let none = setup();
        assert!(none.for_another_process(&args).is_err());
        assert!(none.for_another_process(&args).is_err());
    }
}
