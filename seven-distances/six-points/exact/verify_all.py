"""Independent exact check of the cell (6,7): every pattern outside the 9,160 positive-dimensional ones.

usage: python verify_all.py RELEASE OUTDIR [-j WORKERS] [--limit N] [--hard] [--replay FRACTION]
  RELEASE   rigid6_7.txt.gz of release g7-six-points-v1 (its SHA-256 is pinned below)
  OUTDIR    proofs go to OUTDIR/chunks/<sha256>.gz; run the same command again to resume
  --hard    more relabellings and longer time limits, for patterns that failed before
  --limit   stop after N new patterns (testing)
  --replay  solve nothing: check the saved proofs again, a random FRACTION of them (1 = all)

The engine (folder engine/, by ChatGPT, unchanged) finds and checks one proof per pattern. This driver decides which
patterns it gets. Four groups, 570,369 patterns:
  0, 1  the 504,483 patterns of ChatGPT's plan (dimension undecided before / known finite)
  2     63,857 patterns that ChatGPT's earlier work had set aside as empty (a five-point subset is impossible)
  3     2,029 patterns with an identically zero minor, set aside as already checked
The pattern list is compared with our own enumeration (../enum.c) before anything runs."""
import argparse, collections, csv, gzip, hashlib, json, multiprocessing as mp, os, random, signal, subprocess, sys, time, traceback, types
from pathlib import Path
HERE = Path(__file__).resolve().parent
ENG = HERE / 'engine'
sys.path.insert(0, str(ENG))
import generate, retry, check
from algebra import require, eliminate, validate

RELEASE = 'cbd7d48b042f8a8d0e2525c4c758ee8661bfd5b79d68775c8d732a56db6d598c'
PATTERNS = [446806, 57677, 63857, 2029]
ROWS = [1509456, 139556, 0, 2084]          # what the published list has in each group; 2,668 more lie in the cohort

def digest(p):
    with open(p, 'rb') as f: return hashlib.file_digest(f, 'sha256').hexdigest()

def engine_version():
    for row in (ENG / 'SHA256SUMS').read_text().splitlines():
        h, p = row.split(); require(digest(ENG / p) == h, 'changed engine file ' + p)
    return hashlib.sha256((ENG / 'SHA256SUMS').read_bytes()).hexdigest()

def load_groups():
    """pattern -> group, for all patterns outside the positive-dimensional cohort"""
    cohort = set((ENG / 'cohort.txt').read_text().split()); G = {}; n = 0
    for p, stab, zero, five, base in csv.reader(gzip.open(ENG / 'universe.csv.gz', 'rt')):
        n += 1
        if p in cohort: continue
        G[p] = 2 if five == '2' else 3 if zero != '0' else int(five)
    subprocess.run([str(HERE / 'enum'), '0', '1', str(HERE / 'patterns.txt')], check=True)   # ../enum.c, about 20 s
    ours = {l[:15] for l in open(HERE / 'patterns.txt')}
    require(len(ours) == n == 579529 and ours == cohort | G.keys(), 'pattern list differs from our own enumeration')
    require(len(cohort) == 9160 and [list(G.values()).count(g) for g in range(4)] == PATTERNS, 'group sizes')
    return cohort, G

def load_rows(release, cohort, G):
    require(digest(release) == RELEASE, 'not the pinned release file')
    rows = collections.defaultdict(list); n = [0] * 4; c = 0
    with gzip.open(release, 'rt') as f:
        for l in f:
            p = l[:15]
            if p in cohort: c += 1
            else: rows[p].append(l[16:].strip()); n[G[p]] += 1      # KeyError = a row on an unknown pattern
    require(n == ROWS and c == 2668, 'release row counts')
    return rows

def hard(g, p):
    signal.signal(signal.SIGALRM, generate.alarm); t = generate.cpu(); trials = []
    for seed, sec in [(s, 30) for s in range(1000, 1008)] + [(s, 150) for s in range(2000, 2006)] + [(s, 900) for s in range(3000, 3004)]:
        q, _ = generate.chart(p, seed); signal.alarm(sec)
        try:
            proof, r, f, W = eliminate(q, timeout=sec)
            if f.degree(): validate(q, r[1], f, W)
            trials.append([seed, 'ok']); return [g, p, trials, round(generate.cpu() - t, 3), [proof, r]]
        except (TimeoutError, subprocess.SubprocessError, ValueError) as e: trials.append([seed, type(e).__name__, str(e)[:80]])
        finally: signal.alarm(0)
    return [g, p, trials, round(generate.cpu() - t, 3), None]

def good(pr, r, G, rows):
    """bookkeeping test of one stored record: right pattern, proof accepted, classes in bijection with the rows"""
    g, p = pr[:2]
    require(G[p] == g and r[:2] == [g, p] and pr[4] and len(r) == 9 and r[7] is True, 'bad record ' + p)
    require(r[2] == generate.chart(p, pr[2][-1][0])[0], 'chart ' + p)
    require(sorted(z[0] for _, _, z in r[6]) == list(range(len(rows.get(p, ())))) and all(len(z) == 1 for _, _, z in r[6]), 'rows ' + p)

def one(task):
    g, p, lines, slow = task
    try:
        pr = hard(g, p) if slow else retry.retry(generate.job((g, p)))
        if slow: check.signal = types.SimpleNamespace(SIGALRM=signal.SIGALRM, signal=signal.signal, alarm=lambda s: signal.alarm(20 * s))
        return pr, check.job((pr, [l.split() for l in lines], False))
    except Exception:
        return [g, p, [], 0, None], [g, p, None, 0, traceback.format_exc()]

def again(task):
    pr, r, lines = task
    v = check.job((pr, [l.split() for l in lines], False))
    return bool(v[2]) and json.loads(json.dumps(v[:3] + v[4:])) == r[:3] + r[4:], pr[1]

def read(out, version, G, rows):
    done = {}
    for f in sorted((out / 'chunks').glob('*.gz')):
        b = f.read_bytes(); require(f.stem == hashlib.sha256(b).hexdigest(), 'corrupt file ' + f.name)
        head, batch = json.loads(gzip.decompress(b)); require(head == [RELEASE, version], 'other version ' + f.name)
        for pr, r in batch:
            good(pr, r, G, rows); require(pr[1] not in done, 'duplicate ' + pr[1]); done[pr[1]] = len(r[6])
    return done

def main():
    a = argparse.ArgumentParser(); a.add_argument('release'); a.add_argument('out')
    a.add_argument('-j', type=int, default=os.cpu_count() // 2 or 1); a.add_argument('--limit', type=int)
    a.add_argument('--hard', action='store_true'); a.add_argument('--replay', type=float); a = a.parse_args()
    require(__debug__ and sys.version_info[:2] == (3, 12), 'needs CPython 3.12, without -O')
    out = Path(a.out).resolve(); release = Path(a.release).resolve(); (out / 'chunks').mkdir(parents=True, exist_ok=True)
    version = engine_version(); cohort, G = load_groups(); rows = load_rows(release, cohort, G)
    done = read(out, version, G, rows)
    say = lambda *x: print(time.strftime('%H:%M:%S'), *x, flush=True)
    if a.replay:
        rng = random.Random(1); n = 0
        with mp.get_context('fork').Pool(a.j) as pool:
            for f in sorted((out / 'chunks').glob('*.gz')):
                B = [x for x in json.loads(gzip.decompress(f.read_bytes()))[1] if rng.random() < a.replay]
                for ok, p in pool.imap_unordered(again, [(x, y, rows.get(x[1], ())) for x, y in B]):
                    require(ok, 'replay disagrees on ' + p); n += 1
        return say(f'REPLAYED {n} of {len(done)} saved proofs, no disagreement')
    todo = sorted(G.keys() - done.keys()); random.Random(7).shuffle(todo); todo = todo[:a.limit]
    say(f'{len(done)} patterns already proved, {len(todo)} to do, {a.j} workers')
    batch = []; failed = []; n = 0; start = last = time.monotonic()
    def flush():
        nonlocal batch, last
        if batch:
            z = gzip.compress(json.dumps([[RELEASE, version], batch], separators=(',', ':')).encode(), 6, mtime=0)
            tmp = out / 'tmp'; tmp.write_bytes(z); tmp.replace(out / 'chunks' / (hashlib.sha256(z).hexdigest() + '.gz')); batch = []
        last = time.monotonic(); el = last - start
        say(f'{n}/{len(todo)} done, {len(failed)} open, {el / 3600:.2f} h so far, about {el / max(n, 1) * (len(todo) - n) / 3600:.2f} h left')
    with mp.get_context('fork').Pool(a.j) as pool:
        for pr, r in pool.imap_unordered(one, ((G[p], p, rows.get(p, ()), a.hard) for p in todo)):
            n += 1
            if pr[4] and r[2] and r[7]: good(pr, r, G, rows); batch.append([pr, r])
            else: failed.append([pr, r]); say('OPEN', pr[1], 'no proof found' if not pr[4] else 'checker error' if not r[2] else 'DIFFERS FROM THE LIST')
            if len(batch) >= 2000 or time.monotonic() - last > 120: flush()
    flush()
    (out / 'open.json').write_text(json.dumps(failed))
    done = read(out, version, G, rows); c = [0] * 4; k = [0] * 4
    for p, m in done.items(): c[G[p]] += m; k[G[p]] += 1
    res = dict(result='ALL PROVED' if k == PATTERNS and c == ROWS else 'INCOMPLETE', patterns=k, of=PATTERNS, rigid_sets=c, published=ROWS,
               total=sum(c), open=len(failed), release=RELEASE, engine=version, hours=round((time.monotonic() - start) / 3600, 3))
    (out / 'summary.json').write_text(json.dumps(res, indent=1)); say(json.dumps(res))
if __name__ == '__main__': main()
