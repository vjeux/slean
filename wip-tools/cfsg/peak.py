# peak.py LIMIT_S LIMIT_GB CMD…: its last lines, time and most memory (its children's too)
import subprocess, sys, time, os
lim, gb = float(sys.argv[1]), float(sys.argv[2])
p = subprocess.Popen(sys.argv[3:], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
import threading
out = []; threading.Thread(target=lambda: out.extend(p.stdout), daemon=True).start()
t0 = time.time(); most = 0; end = None
def rss():
    kids = {p.pid}; n = 0; ps = {}
    for d in os.listdir("/proc"):
        if d.isdigit():
            try:
                f = open(f"/proc/{d}/stat").read().rsplit(")", 1)[1].split(); ps[int(d)] = (int(f[1]), int(f[21]) * 4096)
            except (OSError, IndexError): pass
    while n != len(kids): n = len(kids); kids |= {q for q, (pp, _) in ps.items() if pp in kids}
    return sum(ps[k][1] for k in kids if k in ps), kids
while p.poll() is None:
    time.sleep(0.5); r, kids = rss(); most = max(most, r)
    if time.time() - t0 > lim or r > gb * 1e9:
        end = "stopped"
        for k in kids:
            try: os.kill(k, 9)
            except OSError: pass
        p.wait()
time.sleep(0.2)
print("".join(out[-3:]).strip()[:400] or "(nothing printed)", f"| {end or 'exit ' + str(p.returncode)}, {time.time() - t0:.1f} s, most {most / 1e9:.1f} GB")
