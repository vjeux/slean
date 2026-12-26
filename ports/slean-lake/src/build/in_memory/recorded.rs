//! spec 031 FR18: what stands in the traces of a downloaded archive's own modules for a precompiled library of an archive: the hash that
//! stock Lake recorded of it where the archive was packed, as long as Lake would record that library again. So these modules are taken as they
//! came, as stock Lake takes them. The library itself is gone (`crate::build::archive`), and slean runs its modules' IR.
//!
//! What Lake recorded is a fact that no later change makes wrong: of inputs with this hash it made a file with that one. So the inputs' hashes are
//! worked out anew here, of what is there now, and looked for among the recorded ones: a module's C is the one that its trace says, if its other
//! files are, too; its object is that of this C; the library is that of these objects and of the libraries that it's linked with, each of
//! which has to be a recorded one itself. Where one isn't, none above it is, and the library stands there with the code that runs here
//! ([`super::describe`]), as everybody else's does. Only libraries of Lean code alone are taken so: what C code an archive had can't be told here.

use super::*;
use crate::build::common::{recorded_artifact, strings};
use crate::build::consts::facet_lambdas::trace_of_art;
use crate::build::inputs::{Args, Lean, LeanObject, LeanSharedLibrary, Linked, as_stock, target};
use crate::build::trace::{fields, hex, of_hex_opt};
use lean_types::init::system::file_path::FilePath;

/// The value of a job for a hash, if there's one, and what one of those says.
fn hash_obj(hash: Option<u64>) -> Obj {
    hash.map_or_else(|| LString::new(""), hex).into_obj()
}

fn hash_of(value: &Obj) -> Option<u64> {
    of_hex_opt(LString::cast_ref(value).as_str().as_bytes())
}

/// The recorded hash of `file`, made of what has the trace `trace`.
fn made_of(file: FilePath, trace: &Obj) -> Option<u64> {
    let file = crate::build::archive::record_of(&path_of(file.as_obj()));
    let (of, made) = recorded_artifact(&file)?;
    (of == fields(trace).3).then_some(made)
}

fn nil() -> Obj {
    build_trace_nil(LString::new("<nil>"))
}

/// A trace of the files with the hashes `all`, in their order.
fn of_files(all: impl IntoIterator<Item = u64>) -> Obj {
    let all = all.into_iter().map(|h| of_hash(h, LString::new("")));
    all.fold(nil(), build_trace_mix)
}

impl Unit {
    /// The job of the hash that Lake recorded of the shared library, if it's still that one ([`hash_of`]).
    fn recorded(&self, cx: &Cx<'_>, log: Obj) -> Fetched<Obj> {
        let create = |cx: &Cx<'_>, log: Obj| {
            let lib = self.lib();
            if !self.is_archived() || links_c(lib) || !lean_lib::links_modules_c(lib) {
                return Ok((done(hash_obj(None)), log));
            }
            let ((modules, mut jobs), log) = self.built(cx, log)?;
            let (in_c, log) = self.in_c(cx, log)?;
            let (libs, mut log) = self.linked(cx, log)?;
            for lib in libs {
                let job;
                // (one that is linked with itself, through others, has no library)
                (job, log) = lib
                    .recorded(cx, log.clone())
                    .unwrap_or_else(|_| (done(hash_obj(None)), log));
                jobs.push(job);
            }
            jobs.push(in_c);
            let name = LString::new(&format!("{}:recorded", self.name().as_str()));
            let jobs = crate::build::job_monad::collect_array(&LArray::from_vec(jobs), name);
            let (unit, modules) = (self.clone(), Shared::new(modules));
            let body = move |jm: &mut JobM<'_>, all: Obj| {
                let all: Vec<Obj> = LArray::<Obj>::from_obj(all).iter().cloned().collect();
                let (arts, rest) = all.split_at(modules.get().len());
                let (in_c, libs) = rest.split_last().expect("what is in C");
                let libs: Option<Vec<u64>> = libs.iter().map(hash_of).collect();
                let libs = libs.filter(|_| in_c_of(in_c).needs.is_empty());
                let hash = match libs {
                    Some(libs) => unit.made_again(modules.get(), arts, libs, jm)?,
                    None => None,
                };
                Ok(hash_obj(hash))
            };
            Ok((cx.map(jobs, body), log))
        };
        self.beside("recorded", create, cx, log)
    }

    /// What its shared library is linked with, in stock Lake's order (`LeanLib.recBuildShared`, `Module.recBuildDynlib`).
    fn linked(&self, cx: &Cx<'_>, log: Obj) -> Fetched<Vec<Unit>> {
        let library = |lib: &Obj| Unit::Library(Shared::new(lib.clone()));
        let Unit::Module(m) = self else {
            let (libs, log) = self.imports(cx, log)?;
            return Ok((libs.iter().map(library).collect(), log));
        };
        let name = |o: &Obj| ModKey(Name::cast_ref(field(o, 1)).clone());
        let own = name(self.lib());
        let (imports, log) = cx.array(infos::imports(m.get().clone()), log)?;
        let (mut seen, mut all) = (BTreeSet::new(), Vec::new());
        for i in imports.iter() {
            if name(field(i, 0)) == own {
                all.push(Unit::Module(Shared::new(i.clone())));
            } else if seen.insert(name(field(i, 0))) {
                all.push(library(field(i, 0)));
            }
        }
        Ok((all, log))
    }

    /// The recorded hash of its shared library, if Lake made one of `modules`, whose artifacts are `arts`, and of the libraries with the
    /// hashes `libs`.
    fn made_again(
        &self,
        modules: &LArray<Obj>,
        arts: &[Obj],
        libs: Vec<u64>,
        jm: &mut JobM<'_>,
    ) -> Result<Option<u64>, Failed> {
        let mut objects = Vec::with_capacity(arts.len());
        for (m, a) in modules.iter().zip(arts) {
            let Some(c) = crate::build::module_imports::recorded_c_hash(m, a) else {
                return Ok(None);
            };
            // (the job of the C, then that of the object)
            let c = of_hash(c, LString::new("c"));
            let c = trace_of_art("c", c, Some(jm.lean_trace()));
            let args = crate::build::module_imports::leanc_args(m, true);
            let object = LeanObject {
                src: Shared::new(md::c_file(m.clone())),
                include: None,
                args: Args::default().traced("traceArgs", args),
                of_a_module: true,
                lean: Lean::of(jm),
            };
            let trace = as_stock(jm, &object, build_trace_mix(nil(), c))?;
            match made_of(md::module_co_export_file(m.clone()), &trace) {
                Some(object) => objects.push(object),
                None => return Ok(None),
            }
        }
        let args = match self {
            Unit::Library(lib) => lean_lib::link_args(lib.get().clone()),
            Unit::Module(m) => md::module_link_args(m.get().clone()),
        };
        let library = LeanSharedLibrary {
            of: Linked::of(LArray::new(), LArray::new(), false),
            args: Args::default().traced("traceArgs", strings(&args)),
            lean: Lean::of(jm),
            target: target(jm, &LOption::none()),
        };
        let linked = [of_files(objects), of_files(libs)];
        let linked = linked.into_iter().fold(nil(), build_trace_mix);
        let trace = as_stock(jm, &library, linked)?;
        Ok(made_of(self.library_file(), &trace))
    }
}

impl Loads {
    /// `job`, that of the `Dynlib`s that the `lean` of a module of an archive's package loads, with the trace that stock Lake gives it, where
    /// each library that the module imports is the recorded one ([`Unit::recorded`]); else as it is.
    pub(super) fn as_recorded(&self, job: Obj, cx: &Cx<'_>, log: Obj) -> Fetched<Obj> {
        let (mut jobs, mut log) = (vec![job.clone()], log);
        for &i in &self.wanted {
            let (job, l) = self.units[i].recorded(cx, log)?;
            jobs.push(job);
            log = l;
        }
        let caption = || LString::new("import dynlibs");
        let jobs = crate::build::job_monad::collect_array(&LArray::from_vec(jobs), caption());
        let files = self.wanted.iter().map(|&i| self.units[i].library_file());
        let files: Vec<String> = files.map(|f| f.to_string().as_str().to_string()).collect();
        let job = Shared::new(job);
        let body = move |jm: &mut JobM<'_>, all: Obj| {
            let all = LArray::<Obj>::from_obj(all);
            let hashes: Option<Vec<u64>> = all.iter().skip(1).map(hash_of).collect();
            jm.set_trace(match hashes {
                Some(hashes) => {
                    let all = hashes.into_iter().zip(&files);
                    let all = all.map(|(hash, file)| of_hash(hash, LString::new(file)));
                    all.fold(build_trace_nil(caption()), build_trace_mix)
                }
                None => {
                    let done = crate::build::job_monad::wait(job.get().clone());
                    field(field(&done, 1), 1).clone()
                }
            });
            Ok(all.get(0).expect("the libraries").clone())
        };
        Ok((cx.map(jobs, body), log))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR18: what Lake recorded of an archive's file counts for the inputs that it was made of, and for no others. (The trace is
    /// one of Lake's own, of lean-auto's release for Lean v4.36.0.)
    #[test]
    fn a_record_counts_for_its_own_inputs() {
        let dir = std::env::temp_dir().join(format!("slean-recorded-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let library = dir.join("auto_Auto_EmbedLam_LamPrep.so");
        let file = || FilePath::mk(LString::new(&library.to_string_lossy()));
        let of = |all: &[(&str, u64)]| {
            let one = |(what, hash): &(&str, u64)| of_hash(*hash, LString::new(what));
            all.iter().map(one).fold(nil(), build_trace_mix)
        };
        let made = |c: u64| {
            let linked = [of_files([c]), of_files([0xb749_7d9d_cab2_dc1c])];
            let rest = of(&[
                ("traceArgs: #[]", crate::build::trace::NIL),
                ("Lean 4.36.0", 0xbd5d_d4b1_191d_6a49),
                ("x86_64-unknown-linux-gnu", 0x53a0_e893_7c30_7c28),
            ]);
            let rest = LArray::<Obj>::cast_ref(fields(&rest).1).clone();
            let all = linked.into_iter().chain(rest.iter().cloned());
            all.fold(nil(), build_trace_mix)
        };
        let object = 0x21b0_5b1b_64bb_30ea;
        // (nothing was recorded)
        assert_eq!(made_of(file(), &made(object)), None);
        let trace = r#"{"synthetic": false, "schemaVersion": "2025-09-10", "outputs": "e5d374159ac43287.so", "log": [],
            "inputs": [["linkObjs", [["LamPrep.c.o.export", "21b05b1b64bb30ea"]]], ["linkLibs", [["LamConv.so", "b7497d9dcab2dc1c"]]],
             ["traceArgs: #[]", "00000000000006bb"], ["Lean 4.36.0", "bd5dd4b1191d6a49"], ["x86_64-unknown-linux-gnu", "53a0e8937c307c28"]],
            "depHash": "3abbb8830783759a"}"#;
        std::fs::write(crate::build::archive::record_of(&library), trace).unwrap();
        assert_eq!(made_of(file(), &made(object)), Some(0xe5d3_7415_9ac4_3287));
        assert_eq!(made_of(file(), &made(object + 1)), None);
        // (what slean made in the same place says nothing of the archive's)
        std::fs::remove_file(crate::build::archive::record_of(&library)).unwrap();
        std::fs::write(dir.join("auto_Auto_EmbedLam_LamPrep.so.trace"), trace).unwrap();
        assert_eq!(made_of(file(), &made(object)), None);
        let _ = std::fs::remove_dir_all(&dir);
    }
}
