# explore.py BROKEN_LEAN COUNT [ID…]: which families of kernel-fuzz notice each rule broken alone, by how many cases
import subprocess, os, sys, re, json, runpy, concurrent.futures as cf, time
K = "/var/twsvcscm/kp/"; ST = K + "elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"; BR = sys.argv[1]; count = int(sys.argv[2]); CH = 250
sys.argv = ["rules.py", K + "wtrules"] + sys.argv[3:]
T = runpy.run_path(K + "tools/rules.py", run_name="x")["T"]; ids = [int(x) for x in sys.argv[2:]] or list(range(0, len(T) + 1))
D = K + "wtrules/tests/kernel-fuzz/"
src = open(K + "wtrules/xtask/src/kernel_fuzz.rs").read()
fam = [(n, f, re.findall(r'"(\w+)"', o)) for n, f, o in re.findall(r'name: "([^"]+)",\s*file: "([^"]+)",\s*options: &\[([^\]]*)\]', src)]
if os.environ.get("ONLY"): fam = [f for f in fam if f[0] in os.environ["ONLY"].split(",")]
LIM = int(os.environ.get("LIM", "150"))
import threading
LIVE = set()
def watch():
    # a broken rule can make a run grow without end: only this script's own children are looked at
    while True:
        time.sleep(1)
        for p in list(LIVE):
            try:
                if int(open(f"/proc/{p.pid}/statm").read().split()[1]) * 4096 > 5e9: print("past 5 GB, stopped:", p.args[1], flush=True); p.kill()
            except (OSError, IndexError): pass
threading.Thread(target=watch, daemon=True).start()
def one(j):
    f, k, s = j
    env = dict(os.environ, KERNEL_FUZZ_SEED=str(s), KERNEL_FUZZ_COUNT=str(CH), SLEAN_PROOF_CACHE="0", SLEAN_INTERNAL_NO_SESSION_SERVER="1", XDG_CACHE_HOME=f"/tmp/ex-{f}-{k}-{s}", **{"KERNEL_FUZZ_" + o: "1" for o in fam[f][2]})
    if k is not None: env["KERNEL_RULE_BROKEN"] = str(k)
    p = subprocess.Popen([ST if k is None else BR, D + fam[f][1]], env=env, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, cwd="/tmp"); LIVE.add(p)
    try: out, _ = p.communicate(timeout=LIM)
    except subprocess.TimeoutExpired: p.kill(); out, _ = p.communicate()
    LIVE.discard(p)
    subprocess.run(["rm", "-rf", f"/tmp/ex-{f}-{k}-{s}"])
    d = {}
    for a, b in re.findall(r"^(\d+): (.*)$", out, re.M): d[int(a)] = d[int(a)] + "; " + b if int(a) in d else b
    return j, d
def heavy():
    # a CFSG run that takes most of the memory: nothing else beside it
    out = subprocess.run("ps -eo rss,args --no-headers | grep -E 'probe.lean|kc-time' | grep -v grep", shell=True, stdout=subprocess.PIPE, text=True).stdout
    return sum(int(l.split()[0]) for l in out.splitlines()) > 90_000_000
def one_when_room(j):
    while heavy(): time.sleep(5)
    return one(j)
t0 = time.time(); R = {}
jobs = [(f, k, s) for k in [None] + ids for f in range(len(fam)) for s in range(1, 1 + count, CH)]
with cf.ThreadPoolExecutor(int(os.environ.get("KP_JOBS", "60"))) as ex:
    for (f, k, s), v in ex.map(one_when_room, jobs): R.setdefault((f, k), {}).update(v)
res = {}
for k in ids:
    row = []
    for f in range(len(fam)):
        a, b = R[(f, None)], R[(f, k)]
        n = range(1, 1 + count)
        row.append((sum(a.get(i, "none") != b.get(i, "none") for i in n), sum(a.get(i, "none").split()[0] != b.get(i, "none").split()[0] for i in n), sum(a.get(i, "").startswith("reject") and b.get(i, "").startswith("accept") for i in n)))
    name = T[k - 1][0] if k else "none broken"; res[name] = {fam[f][0]: row[f] for f in range(len(fam))}
    print(f"{k:3} {name[:78]:78}", " ".join(f"{x[0]:4}" for x in row), "| wrongly accepted", sum(x[2] for x in row), flush=True)
print("families:", ", ".join(f[0] for f in fam)); print("not noticed:", [k for k in ids if k and not any(x[0] for x in res[T[k - 1][0]].values())]); print(f"{time.time() - t0:.0f} s")
json.dump(res, open(K + "out/" + os.environ.get("OUT", "explore") + ".json", "w"), indent=1)
