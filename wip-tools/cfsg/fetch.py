# fetch.py: the .olean and .ir files of the CFSG modules below and all they import, from the two public builds
# (Hugging Face, MoteMath): the ranges of the shards that hold them, unpacked into cf/ and tcx/
import json, os, subprocess, concurrent.futures as cf
E = os.environ
HF = "https://huggingface.co/datasets/MoteMath/lean-builds-"
B = {"cf": HF + "AxiomMath-CFSG/resolve/main/builds/v4.35.0-rc3/x86_64-unknown-linux-gnu/69cb972f587a-a758e00f40956ead/",
     "tcx": HF + "TauCetiProject-TauCeti/resolve/main/builds/v4.35.0-rc3/x86_64-unknown-linux-gnu/6e0c6acab5f4-9ef1039bcd211fd2/"}
WANT = """CFSG.LocalAnalysis.EvenSporadicStandard.M12Std.YoshW
CFSG.HardMathSupport.Curtis.NaturalModuleCensus.ExcCross.ExcE6CWCard
Certificates.Kernel.PermCent.U43SpGlue
Certificates.Kernel.J2Cover.K19
Certificates.Kernel.S63K.O4238
CFSG.YGroups.DCE.B433Check
Certificates.Kernel.SporSch.Ru.Q7307
Certificates.Kernel.SporSch.Ru.Glue7046
Certificates.Kernel.KGC31M23.CosGlue
CFSG.Sporadic.ONOddCore.PrimBase
Certificates.Kernel.HS589207.Final
CFSG.Certificates.Kernel.LyGlue.WordPtSound
Certificates.Kernel.Fi23T.Lists
Certificates.Kernel.D43.HexG
Certificates.Kernel.D43.HexP
Certificates.Kernel.J1Syl.Words""".split()
open("mods", "w").write("\n".join(WANT) + "\n")
OPT = f'proxy = "https://fwdproxy:8082"\nproxy-cert = "{E["THRIFT_TLS_CL_CERT_PATH"]}"\nproxy-key = "{E["THRIFT_TLS_CL_KEY_PATH"]}"\nlocation\nfail\nsilent\nshow-error\nretry = 5\nretry-all-errors\n'
def curl(items, par):
    with open("curl.cfg", "w") as f: f.write("next\n".join(OPT + f'url = "{u}"\noutput = "{o}"\n' + (f'range = "{r}"\n' if r else "") for u, o, r in items))
    subprocess.run(["curl", "--parallel", "--parallel-max", str(par), "--config", "curl.cfg"], check=True)
need = [(B[k] + "shards/" + n, f"{k}-{n}", None) for k in B for n in ("modules.jsonl", "frames.jsonl") if not os.path.exists(f"{k}-{n}")]
if need: curl(need, 4)
imp, of = {}, {}
for k in B:
    for l in open(f"{k}-modules.jsonl"):
        d = json.loads(l); imp[d["module"]] = d["imports"]; of[d["module"]] = k
seen, st = set(), list(WANT)
while st:
    m = st.pop()
    if m in seen: continue
    seen.add(m); st += imp.get(m, [])
print(sum(of.get(m) == "cf" for m in seen), "modules of CFSG,", sum(of.get(m) == "tcx" for m in seen), "of TauCeti,", sum(m not in of for m in seen), "others")
items = []
for k in B:
    os.makedirs("dl/" + k, exist_ok=True); by = {}
    for l in open(f"{k}-frames.jsonl"):
        d = json.loads(l)
        if d["module"] in seen: by.setdefault(d["shard"], []).append((d["offset"], d["offset"] + d["length"]))
    for s, rs in by.items():
        rs.sort(); out = [list(rs[0])]
        for a, b in rs[1:]:
            if a - out[-1][1] <= 400_000: out[-1][1] = max(out[-1][1], b)
            else: out.append([a, b])
        items += [(B[k] + s, f"dl/{k}/{os.path.basename(s)}.{a}", f"{a}-{b-1}", b - a) for a, b in out]
left = [i for i in items if not (os.path.exists(i[1]) and os.path.getsize(i[1]) == i[3])]
print(len(left), "ranges,", sum(i[3] for i in left) / 1e9, "GB")
if left: curl([i[:3] for i in left], 32)
def unpack(i):
    k = i[1].split("/")[1]; os.makedirs(k, exist_ok=True)
    subprocess.run(f"zstd -dc {i[1]} 2>/dev/null | tar -i -xf - -C {k} --wildcards '*.olean' '*.olean.*' '*.ir' 2>/dev/null", shell=True)
with cf.ThreadPoolExecutor(24) as ex: list(ex.map(unpack, items))
R = {"cf": "cf/.lake/build/lib/lean/", "tcx": "tcx/.lake/build/lib/lean/"}
print("still missing:", [m for m in seen if m in of and not all(os.path.exists(R[of[m]] + m.replace(".", "/") + x) for x in (".olean", ".ir"))][:10])
