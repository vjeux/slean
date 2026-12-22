import subprocess, sys, os, concurrent.futures as cf
# fuzz.py FIRST COUNT CHUNK LEAN... : verdicts of each lean against the first's
first, count, chunk = map(int, sys.argv[1:4]); leans = dict(a.split("=", 1) for a in sys.argv[4:])
def run(k):
    who, s = k
    env = dict(os.environ, KP_SEED=str(s), KP_COUNT=str(chunk), SLEAN_PROOF_CACHE="0")
    try:
        r = subprocess.run([leans[who], os.environ.get("KP_FILE", "conv_fuzz.lean")], env=env, capture_output=True, text=True, timeout=1500)
        out, err = r.stdout, r.stderr
    except subprocess.TimeoutExpired as e:
        out, err = (e.stdout or b"").decode(), "TIMEOUT"
    v = {}
    for l in out.split("\n"):
        p = l.split(": ", 1)
        if len(p) == 2 and p[0].isdigit(): v[int(p[0])] = p[1]
    if err.strip(): sys.stderr.write(f"{who} {s}: {err.strip()[:300]}\n")
    return who, v
jobs = [(w, s) for s in range(first, first + count, chunk) for w in leans]
res = {w: {} for w in leans}
with cf.ThreadPoolExecutor(int(os.environ.get("KP_JOBS", "48"))) as ex:
    for w, v in ex.map(run, jobs): res[w].update(v)
ref = list(leans)[0]
from collections import Counter
def kind(x, y):
    # a verdict may be followed by a hash of what was generated and by further answers
    a, b = (x or "none").split(), (y or "none").split()
    if a[:1] != b[:1] or a[:1] != ["accept"]: return (a[0], b[0] if a[:1] != b[:1] else b[0] + ", another message")
    return ("accept", "accept, other constants" if a[1:2] != b[1:2] else "accept, other answers")
print(ref, Counter(v.split()[0] for v in res[ref].values()).most_common(6))
for w in list(leans)[1:]:
    diff = [i for i in res[ref] if (res[w].get(i) or "").strip() != res[ref][i].strip()]
    c = {}
    for i in sorted(diff): c.setdefault(kind(res[ref][i], res[w].get(i)), []).append(i)
    print(w, "of", len(res[ref]), "differ", len(diff))
    for k, l in sorted(c.items(), key=lambda x: -len(x[1])): print("   ", k, len(l), l[:int(os.environ.get("KP_LIST", "20"))])
