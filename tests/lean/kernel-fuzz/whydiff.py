# whydiff.py LEAN FILE FIRST COUNT [VAR=1 ...]: rejections whose kind, context or text differ from stock's, by what differs
import subprocess, os, sys, re
import concurrent.futures as cf
from collections import Counter
ST = "/var/twsvcscm/kp/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
SL, F, first, count = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]); extra = dict(a.split("=") for a in sys.argv[5:])
J = int(extra.pop("JOBS", "8")); CH = int(extra.pop("CHUNK", "50"))
def one(k):
    l, s = k
    env = dict(os.environ, KP_SEED=str(s), KP_COUNT=str(CH), KP_WHY="all", SLEAN_PROOF_CACHE="0", **extra)
    return k, subprocess.run([l, F], env=env, capture_output=True, text=True, cwd="/var/twsvcscm/kp/probes").stdout.split("\n")
with cf.ThreadPoolExecutor(J) as e: R = dict(e.map(one, [(l, s) for s in range(first, first + count, CH) for l in (ST, SL)]))
c = Counter(); ex = {}; n = same = lost = 0
def parts(x):
    held = re.search(r" \[[^\]]*\]$", x) if extra.get("KP_DECLS") else None
    h = held.group(0) if held else None
    if held: x = x[:held.start()]
    m = re.match(r"^\d+: (\w+)(?: (\w+)(?: (\[.*?\]))? (\(kernel\).*))?", x)
    return (*m.groups(), h) if m else (x[:40], None, None, None, h)
for s in range(first, first + count, CH):
    a, b = R[(ST, s)], R[(SL, s)]
    if len(b) < len(a): lost += 1; continue
    for x, y in zip(a, b):
        if not x: continue
        n += 1
        if x == y: same += 1; continue
        p, q = parts(x), parts(y)
        what = tuple(w for w, u, v in zip(("verdict", "kind", "context", "text", "held"), p, q) if u != v) or ("rest",)
        k = (what, p[1], q[1]); c[k] += 1; ex.setdefault(k, []).append((x, y))
print("lines", n, "same", same, "lost chunks", lost)
for k, m in c.most_common(20):
    print(m, k)
    for x, y in ex[k][:2]: print("    stock:", x[:330]); print("    slean:", y[:330])
