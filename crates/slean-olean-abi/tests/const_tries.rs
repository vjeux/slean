//! spec 036 FR4: v4.37's per-module constant tries (`ModuleData.constTrie?`/`extraConstTrie?`,
//! built by Lean's `ModuleData.setupTries` when it wrote the files) as lean-containers walks them:
//! every module of the reference toolchain's `Init`, read with slean-olean-abi's format-4 reader
//! through slean-env's `readModuleDataParts`, finds each of its constants (the same object as
//! `constants[i]`) and each extra constant name, and misses a name it does not declare. Runs on a
//! v4.37 build with LEAN_SYSROOT on the v4.37 toolchain; elsewhere it is compiled out.
