//! Step 121 (spec 044 FR51): what stays of the memory of a build's modules once they ended.

use super::{run_in, write};
use std::path::Path;

/// What each module does, `NN` its number: it declares a structure and what is derived for it, functions that it
/// runs, notation, a command, a simproc and a lemma for `simp`, and proves by several tactics.
const MODULE: &str = "import Lean
open Lean Elab Command Meta Simp
namespace MNN
structure S where
  a : Nat
  b : String
  deriving Repr, BEq, Hashable, Inhabited, DecidableEq
def f (n : Nat) : Nat := Id.run do
  let mut s := NN
  for i in [0:n] do s := s + i
  return s
def g (n : Nat) : Nat := n + NN
#eval f 1000
#eval { a := f 10, b := s!\"{f 3}\" : S }
syntax \"fooNN\" term : term
macro_rules | `(fooNN $t) => `($t + NN)
theorem byFoo : (fooNN 1) = 1 + NN := rfl
elab \"countNN\" : command => do
  let n := (← getEnv).constants.map₂.foldl (fun n _ _ => n + 1) 0
  if n == 0 then throwError \"none\"
countNN
simproc isG (g 0) := fun _ => return .done { expr := mkNatLit NN, proof? := none }
@[simp] theorem g_one : g 1 = 1 + NN := rfl
theorem both (a b : Nat) (h : a = b) : a + g 1 = b + (1 + NN) := by simp [h]
theorem lin (a b c : Nat) (h : a < b) : a + c < b + c + NN := by omega
theorem byInduction (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih => grind
end MNN
";

/// The modules of the two builds: the first has what every build keeps (the imports kept for later modules, the
/// code of what they call), the second what stays for each module besides.
const FEW: usize = 24;
const MANY: usize = 120;

/// Builds [`FEW`] such modules in one process, then [`MANY`] in another: the second keeps fewer pages more than half
/// as many as it has modules more. One block that outlives its module and isn't made under `alloc::persistent`
/// keeps 64 KiB, so one such place in the code keeps a page for each module.
pub(super) fn wrong(
    root: &Path,
    lake: &Path,
    sysroot: (&str, &str),
) -> Result<Vec<String>, String> {
    if !cfg!(target_os = "linux") {
        // (elsewhere each module has a process of its own)
        return Ok(Vec::new());
    }
    let _ = std::fs::remove_dir_all(root);
    let mut stay = Vec::new();
    for modules in [FEW, MANY] {
        let dir = root.join(modules.to_string());
        write(
            &dir.join("lakefile.toml"),
            "name = \"kept\"\ndefaultTargets = [\"K\"]\n[[lean_lib]]\nname = \"K\"\nglobs = [\"K.+\"]\n",
        )?;
        write(&dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        for k in 0..modules {
            let text = MODULE.replace("NN", &k.to_string());
            write(&dir.join(format!("K/M{k}.lean")), &text)?;
        }
        let log = dir.join("log.txt");
        let env = [
            sysroot,
            ("LEAN_NUM_THREADS", "8"),
            ("SLEAN_LOG", &format!("lake-worker={}", log.display())),
        ];
        let built = run_in(&dir, lake, &["build"], &env)?;
        if built.code != 0 {
            return Ok(vec![format!(
                "{modules} modules: exit {}\n{}{}",
                built.code, built.out, built.err
            )]);
        }
        let log = std::fs::read_to_string(&log).map_err(|e| e.to_string())?;
        let pages = |l: &str| {
            l.split_once(" pages of modules that ended stay")?
                .0
                .parse()
                .ok()
        };
        match log.lines().find_map(pages) {
            Some(pages) => stay.push(pages),
            None => return Ok(vec![format!("the build doesn't say what stays\n{log}")]),
        }
    }
    let (few, many): (usize, usize) = (stay[0], stay[1]);
    let more = many.saturating_sub(few);
    let most = (MANY - FEW) / 2;
    Ok((more > most)
        .then(|| {
            format!(
                "{few} pages stay for {FEW} modules and {many} for {MANY}, {more} more, not at most {most}: `SLEAN_LOG=heap-sites` says for whose blocks"
            )
        })
        .into_iter()
        .collect())
}
