# run.py LIMIT_S [MODULE…]: stock Lean's kernel and slean's on every declaration of each module, one module at a time,
# one thread each: res/<module>.stock and .slean, and a line for each
import os, subprocess, sys, time, re
LIM = float(sys.argv[1]); mods = sys.argv[2:] or open("mods").read().split()
P = [os.path.abspath(p) for p in open("paths").read().split()]
ST = os.path.abspath("lean-4.35.0-rc3-linux/bin/lean"); SL = "/var/twsvcscm/kp/bin/kc-time"
def peak(pid):
    try: return next(int(l.split()[1]) // 1024 for l in open(f"/proc/{pid}/status") if l.startswith("VmHWM"))
    except (OSError, StopIteration): return 0
MEM = float(os.environ.get("MEM_GB", "140")) * 1024
def mb(pid, key):
    try: return next(int(l.split()[1]) // 1024 for l in open(f"/proc/{pid}/status") if l.startswith(key))
    except (OSError, StopIteration): return 0
for m in mods:
    env = dict(os.environ, LEAN_PATH=":".join(P))
    cmds = {"stock": [ST, "-s", "1048576", "--run", "probe.lean", m],
            "slean": [SL, "--olean", "--cold-proofs", "--stats", f"--roots={m}", f"--modules={m}", *P, "-j", "1"]}
    # one after the other: a group can take 70 GB in each
    print(m, flush=True)
    for k, c in cmds.items():
        t0 = time.time(); hw = 0; end = None
        p = subprocess.Popen(c, env=env, stdout=open(f"res/{m}.{k}", "w"), stderr=subprocess.STDOUT)
        while p.poll() is None:
            time.sleep(0.3); hw = max(hw, mb(p.pid, "VmHWM"))
            if time.time() - t0 > LIM or mb(p.pid, "VmRSS") > MEM: p.kill(); p.wait(); end = "stopped (" + ("time" if time.time() - t0 > LIM else "memory") + ")"
        ls = [re.match(r"(\d+) ms (\S+): (.*?) \(memory (\d+) MB before, (\d+)", l) for l in open(f"res/{m}.{k}")]
        ls = [x for x in ls if x]
        slow = sorted(ls, key=lambda x: -int(x[1]))[:3]
        print(f"  {k}: ended {end or p.returncode} after {time.time() - t0:.0f} s, most memory {hw} MB; {len(ls)} declarations in {sum(int(x[1]) for x in ls)/1000:.1f} s, {sum(x[3] != 'accept' for x in ls)} not accepted; " + ", ".join(f"{x[2].split('.')[-1]} {int(x[1])/1000:.2f} s (memory {x[4]} -> {x[5]} MB)" for x in slow), flush=True)
