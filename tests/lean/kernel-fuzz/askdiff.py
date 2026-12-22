import subprocess, os, sys, re
import concurrent.futures as cf
from collections import Counter
ST = "/var/twsvcscm/kp/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"; SL = sys.argv[1]; N = int(sys.argv[2]); why = sys.argv[3:] 
def one(k):
    l, s = k
    env = dict(os.environ, KP_SEED=str(s), KP_COUNT="250", KP_ASK="1", KP_BAD="1", SLEAN_PROOF_CACHE="0", **({"KP_WHY": "1"} if why else {}))
    return k, subprocess.run([l, "/var/twsvcscm/kp/probes/kernel_fuzz.lean"], env=env, capture_output=True, text=True).stdout.split("\n")
with cf.ThreadPoolExecutor(60) as e: R = dict(e.map(one, [(l, s) for s in range(1, N + 1, 250) for l in (ST, SL)]))
c = Counter(); ex = {}
for s in range(1, N + 1, 250):
    for x, y in zip(R[(ST, s)], R[(SL, s)]):
        p, q = x.split(), y.split()
        for i, (u, v) in enumerate(zip(p[2:], q[2:])):
            if u != v:
                f = lambda t: re.sub(r"\d{6,}", "#", t)
                k = (["whnf a", "check a", "whnf b", "check b", "defeq"][i], f(u), f(v)); c[k] += 1; ex.setdefault(k, []).append(p[0])
for k, n in c.most_common(30): print(n, k, ex[k][:5])
