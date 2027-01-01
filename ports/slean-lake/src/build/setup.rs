//! spec 017 FR102: a module's setup on its way to the `lean` or the `leanir` that reads it, where the modules are packs.
//!
//! Stock Lake writes it into a file, which it names in the command (`--setup M.setup.json`) and leaves there. It names every module below this one with its files, so these files of a large
//! project are many times as large as its modules. Here no file has that name. A run in Lake's own process gets the setup itself, if `lean` would read the same from its text (proofs/SetupInMemory.lean); one in another process finds that text in a file that only this run
//! knows of, and that goes with it. What the log and the trace say of the command is stock Lake's. Only where the command doesn't end well, and somebody may want to run it once more as it's
//! shown, is the file there by its name, until a build makes the module.

#![forbid(unsafe_code)]

use lean_obj::Shared;
use lean_types::lean::setup::ModuleSetup;
use slean_base::hash::Digest;
use slean_base::observe::mutate;
use slean_base::sync::Mutex;
use std::path::{Path, PathBuf};

/// The setup of a module.
pub struct Setup {
    setup: Shared<ModuleSetup>,
    /// Whether who reads what a file says of it has this very setup again.
    reads_back: bool,
    /// What a file says of it.
    text: fn(&ModuleSetup) -> String,
    /// What the command calls it.
    name: String,
    /// Where it is for another process, once one was to read it, and the digest of what's there.
    file: Mutex<Option<(PathBuf, Digest)>>,
}

impl Setup {
    /// The setup `setup`, of which a file says `text`, and which a command calls `name`. `reads_back`: whether who reads that text has this very setup again.
    pub(crate) fn new(
        (setup, reads_back): (ModuleSetup, bool),
        text: fn(&ModuleSetup) -> String,
        name: &str,
    ) -> Setup {
        Setup {
            setup: Shared::new(setup),
            reads_back,
            text,
            name: name.to_owned(),
            file: Mutex::new(None),
        }
    }

    /// What a run in this process is given. None where the text says something else, or what Lean refuses: then it's for another process, which reads that.
    pub fn in_memory(&self) -> Option<&Shared<ModuleSetup>> {
        self.reads_back.then_some(&self.setup)
    }

    /// What a file says of it.
    pub(crate) fn text(&self) -> String {
        (self.text)(self.setup.get())
    }

    /// Whether a run was given this one that says to have read a file with the digest `read`, or none: then it was given in memory, and nobody but this process can do that.
    pub(crate) fn is_what(&self, read: Option<Digest>) -> bool {
        let file = self.file.lock().unwrap_or_else(|e| e.into_inner());
        match read {
            Some(read) => file.as_ref().is_some_and(|(_, its)| *its == read),
            None => self.reads_back,
        }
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
            let text = self.text();
            std::fs::write(&new, &text).inspect_err(|_| {
                let _ = std::fs::remove_file(&new);
            })?;
            *file = Some((new, slean_base::hash::digest(text.as_bytes())));
        }
        let at = file.as_ref().map(|(file, _)| file.to_string_lossy());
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
        let its = file.as_ref().and_then(|(file, _)| name(file));
        match (its, name(Path::new(&self.name))) {
            (Some(its), Some(shown)) if text.contains(&its) => text.replace(&its, &shown),
            _ => text,
        }
    }

    /// The command that reads it hasn't ended well: the file is there as that calls it, for whoever runs it again. (One that can't be written is no more than that.)
    pub(crate) fn stays(&self) {
        let file = Path::new(&self.name);
        mutate("write", file);
        let _ = slean_base::replace::replace_file(file, self.text().as_bytes());
    }
}

impl Drop for Setup {
    fn drop(&mut self) {
        let file = self.file.get_mut().unwrap_or_else(|e| e.into_inner());
        let _ = file.take().map(|(file, _)| std::fs::remove_file(file));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A module's setup with nothing in it.
    fn of_nothing() -> ModuleSetup {
        use lean_obj::{LArray, Obj};
        use lean_types::containers::OptionApi as _;
        use lean_types::init::prelude::{Name, NameApi as _};
        use lean_types::lean::setup::ModuleSetupApi as _;
        use lean_types::lean::util::lean_options::{LeanOptions, LeanOptionsApi as _};
        let (none, empty) = (lean_types::Option::none, || Obj::boxed(1));
        let options = LeanOptions::mk(empty());
        ModuleSetup::mk(
            Name::anonymous(),
            none(),
            false,
            lean_types::Option::none(),
            empty(),
            LArray::new(),
            LArray::new(),
            options,
        )
    }

    /// spec 017 FR102: a run in this process is given the setup itself, but for one whose text says something else: then it's in no memory of a run's.
    #[test]
    fn a_setup_whose_text_says_something_else_is_given_to_nobody() {
        let setup = |reads_back| Setup::new((of_nothing(), reads_back), |_| "{}".into(), "M");
        assert!(setup(true).in_memory().is_some());
        assert!(setup(false).in_memory().is_none() && !setup(false).is_what(None));
    }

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
        let setup = || Setup::new((of_nothing(), true), |_| "{}\n".into(), &name);
        let args = ["M.lean", "--setup", &name, "--json"].map(String::from);
        let one = setup();
        assert_eq!((&*one.text(), one.name()), ("{}\n", &*name));
        let digest = slean_base::hash::digest(b"{}\n");
        assert!(one.is_what(None) && !one.is_what(Some(digest)));
        assert_eq!(one.said(name.clone()), name);
        assert!(files().is_empty());
        let first = one.for_another_process(&args).unwrap();
        assert_eq!(files(), [PathBuf::from(&first[2])]);
        assert!(one.is_what(Some(digest)) && !one.is_what(Some([0; 32])));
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
