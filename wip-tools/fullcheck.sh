# fullcheck.sh WORKTREE TARGET BASE LOG : the push's full checks on the worktree's commit
cd /var/twsvcscm/kp/$1 && git log --oneline -1 | cut -c1-80; git status --short | head -3
mkdir -p target ../$2/release; ln -sfn /var/twsvcscm/kp/lean4-tests target/lean4; ln -sfn /var/twsvcscm/kp/$2/release target/release
export PATH=/var/twsvcscm/kp/rust/bin:$PATH CARGO_INCREMENTAL=0 LEAN_SYSROOT=/var/twsvcscm/kp/elan/toolchains/leanprover--lean4---v4.36.0 ELAN_HOME=/var/twsvcscm/kp/elan CARGO_TARGET_DIR=/var/twsvcscm/kp/$2 SLEAN_CHECK_ONLY=1 SLEAN_PROOF_CACHE=0
/usr/bin/time -f "%e s" cargo xtask pre-push --no-fetch --base $3 > /var/twsvcscm/kp/$4 2>&1; echo "pre-push exit=$?"
grep -v jemalloc /var/twsvcscm/kp/$4 | tail -8 | cut -c1-300
