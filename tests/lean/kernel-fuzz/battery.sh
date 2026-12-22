# battery.sh WORKTREE TARGET : toolchain, then the generators against stock
cd /var/twsvcscm/kp/$1 && export PATH=/var/twsvcscm/kp/rust/bin:$PATH CARGO_TARGET_DIR=/var/twsvcscm/kp/$2 CARGO_INCREMENTAL=0 LEAN_SYSROOT=/var/twsvcscm/kp/elan/toolchains/leanprover--lean4---v4.36.0 ELAN_HOME=/var/twsvcscm/kp/elan SLEAN_PROOF_CACHE=0
touch engines/slean-kernel/src/lib.rs ports/slean-kernel-lean/src/lib.rs
cargo xtask slean --core-of-any-compiler > /var/twsvcscm/kp/$1-build.log 2>&1; echo "build exit=$?"
T=$PWD/target/slean-toolchain/bin/lean; ST=$LEAN_SYSROOT/bin/lean; cd /var/twsvcscm/kp/probes; export KP_JOBS=120
/usr/bin/time -f "depth test: %e s %M KB" $T ../$1/ports/slean-kernel-lean/tests/data/fast_kernel_depth_count.lean > /tmp/ms/depth.out 2> /tmp/ms/depth.err; tail -1 /tmp/ms/depth.err; diff /tmp/ms/depth.out ../$1/ports/slean-kernel-lean/tests/data/fast_kernel_depth_count.expected > /dev/null && echo "depth test: as stock"
N=${3:-20000}
run() { echo "== $*"; env "$@" python3 fuzz_any.py 1 $N 250 stock=$ST new=$T 2>&1 | cut -c1-260 | head -9; }
run KP_FILE=kernel_fuzz.lean KP_NOMDATA=1
run KP_FILE=kernel_fuzz.lean
run KP_FILE=kernel_fuzz.lean KP_BAD=1
run KP_FILE=kernel_fuzz.lean KP_ASK=1
run KP_FILE=kernel_fuzz.lean KP_ASK=1 KP_BAD=1
run KP_FILE=kernel_fuzz_ind.lean KP_NOMDATA=1 KP_WHY=1
run KP_FILE=kernel_fuzz_ind.lean KP_WHY=1
