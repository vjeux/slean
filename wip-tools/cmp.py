# cmp.py FILE LEAN FROM COUNT JOBS [VAR=VALUE…]: stock against LEAN on a generator's cases
import subprocess, os, sys, re, concurrent.futures as cf
K = "/var/twsvcscm/kp/"; ST = K + "elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
F, L, a, n, j = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); more = dict(x.split("=", 1) for x in sys.argv[6:]); CH = 250
def ask(lean, s):
    env = dict(os.environ, KERNEL_FUZZ_SEED=str(s), KERNEL_FUZZ_COUNT=str(CH), SLEAN_PROOF_CACHE="0", SLEAN_INTERNAL_NO_SESSION_SERVER="1", XDG_CACHE_HOME=f"/tmp/cmp-{s}-{lean == ST}", **more)
    try: out = subprocess.run([lean, F], env=env, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, timeout=900).stdout
    except subprocess.TimeoutExpired: out = ""
    subprocess.run(["rm", "-rf", env["XDG_CACHE_HOME"]])
    return {int(x): y for x, y in re.findall(r"^(\d+): (.*)$", out, re.M)}
def one(s): return s, ask(ST, s), ask(L, s)
bad = []
with cf.ThreadPoolExecutor(j) as ex:
    for s, x, y in ex.map(one, range(a, a + n, CH)):
        for i in range(s, s + CH):
            if x.get(i, "none") != y.get(i, "none") or i not in x: bad.append((i, x.get(i, "none"), y.get(i, "none")))
print(len(bad), "of", n, "differ;", sum(p.split()[0] != q.split()[0] for _, p, q in bad), "in the verdict:", [b[0] for b in bad][:40])
for b in bad[:12]: print(f"  {b[0]}\n    {b[1][:300]}\n    {b[2][:300]}")
