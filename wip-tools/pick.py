# pick.py: for each rule the family that notices it most, from the runs of explore.py
import json, runpy, sys, collections
K = "/var/twsvcscm/kp/"
a = json.load(open(K + "out/all2.json")); r = json.load(open(K + "out/rare2.json"))
sys.argv = ["rules.py", K + "wtrules"]
T = runpy.run_path(K + "tools/rules.py", run_name="x")["T"]
by = {}; low = []
for n, _ in T:
    c = {f: 2 * x[0] for f, x in a[n].items() if f != "rules met rarely"}
    c["rules met rarely"] = r[n]["rules met rarely"][0]
    f = max(c, key=lambda f: c[f]); by[n] = f
    if c[f] < 10: low.append((c[f], n, f))
json.dump(by, open(K + "tools/by.json", "w"), indent=1)
print(collections.Counter(by.values()))
for x in sorted(low): print(x)
