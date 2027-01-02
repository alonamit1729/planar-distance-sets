#!/usr/bin/env python3
"""Recompile, into <root>/out, every module of <root>/Erdos89 that is modified or imports a modified one
(transitively), in import order, with `lean -R <root> -o ... -i ...`. LEAN_PATH must hold the original build;
out/ is put in front of it. usage: rebuild_revdeps.py <root> <jobs> <modified module> ..."""
import os, re, subprocess as sp, sys, time, concurrent.futures as cf
from pathlib import Path
root = Path(sys.argv[1]).resolve(); jobs = int(sys.argv[2]); modified = set(sys.argv[3:])
files = {".".join(p.relative_to(root).with_suffix("").parts): p for p in sorted((root / "Erdos89").rglob("*.lean"))}
files["Erdos89"] = root / "Erdos89.lean"
imp = re.compile(r"^(?:public |meta |private )*import (?:all )?([\w.]+)", re.M)
deps = {k: {d for d in imp.findall(p.read_text(encoding="utf-8")) if d in files} for k, p in files.items()}
need = set(modified)
changed = True
while changed:
    changed = False
    for k, ds in deps.items():
        if k not in need and ds & need:
            need.add(k); changed = True
out = root / "out"; out.mkdir(exist_ok=True)  # must already hold a copy of the original oleans
env = dict(os.environ); env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]
(root / "logs").mkdir(exist_ok=True); log = open(root / "logs" / "rebuild.log", "w")
print("MODULES TO REBUILD", len(need), "of", len(files), file=log, flush=True)
def run(k):
    src = files[k]; t = out / src.relative_to(root).with_suffix(".olean"); t.parent.mkdir(parents=True, exist_ok=True)
    s = time.time()
    r = sp.run(["lean", "-R", str(root), "-o", str(t), "-i", str(t.with_suffix(".ilean")), str(src)],
               stdout=sp.PIPE, stderr=sp.STDOUT, text=True, env=env, cwd=root)
    (root / "logs").mkdir(exist_ok=True); (root / "logs" / (k + ".log")).write_text(r.stdout)
    return k, r.returncode, time.time() - s, r.stdout.count("warning:"), r.stdout.count("error")
done, pending, running, failed = set(), set(need), {}, []
with cf.ThreadPoolExecutor(jobs) as pool:
    while pending or running:
        for k in sorted(k for k in pending if (deps[k] & need) <= done)[: jobs - len(running)]:
            running[pool.submit(run, k)] = k; pending.remove(k)
        if not running: break
        for f in cf.wait(running, return_when=cf.FIRST_COMPLETED)[0]:
            running.pop(f); k, rc, dt, w, e = f.result()
            print(("OK  " if rc == 0 else "FAIL"), k, "%.1fs" % dt, "warnings=%d" % w, "errors=%d" % e, file=log, flush=True)
            if rc == 0: done.add(k)
            else: failed.append(k)
print("REBUILT %d of %d; failed %s; blocked %s" % (len(done), len(need), failed, sorted(pending)), file=log, flush=True)
