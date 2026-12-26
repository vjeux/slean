import Lean
open Lean

/-! Lean.Shell's computed constants (Shell.lean:102-214), now Rust globals so the module starts
up on init_steps, against Lean: the short version string, the version header (what
`lean --version` prints), the features string and the default trust level, read with evalConst. And
the libraries that the release bundles, which are another one's in a patch release (spec 036 FR15). -/

def shellPriv (s : String) : Name :=
  Name.mkStr (Name.mkStr (Name.mkNum `_private.Lean.Shell 0) "Lean") s

unsafe def readShell : CoreM Unit := do
  let env ← getEnv
  let get (s : String) : CoreM String := do
    match env.evalConst String {} (shellPriv s) (checkMeta := false) with
    | .ok v => pure v
    | .error e => pure s!"error {e}"
  let short ← get "shortVersionString"
  IO.println (short == (if version.specialDesc ≠ "" then s!"{versionStringCore}-{version.specialDesc}" else if version.isRelease then versionStringCore else s!"{versionStringCore}-pre"))
  let header ← get "versionHeader"
  IO.println (header.startsWith s!"Lean (version {short}" && header.endsWith ")")
  IO.println (← get "featuresString")
  match env.evalConst UInt32 {} (shellPriv "defaultTrustLevel") (checkMeta := false) with
  | .ok v => IO.println v
  | .error e => IO.println s!"error {e}"
  IO.println s!"libuv {Lean.libUVVersion}, OpenSSL {Lean.openSSLVersion}"
  -- (since v4.37.0)
  if env.contains `Lean.openSSLLinkedVersion then
    match env.evalConst Nat {} `Lean.openSSLLinkedVersion with
    | .ok v => IO.println s!"linked with {v}"
    | .error e => IO.println s!"error {e}"

#eval readShell
