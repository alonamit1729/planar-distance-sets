"""Collect the classification of cell (6,7) from the run outputs.

inputs (in DIR, default '.'):
  six-points-solutions.jsonl.gz   solve6.py over all 579,529 patterns (first AWS run; sorted values)
  rerun-zero-minors.jsonl.gz      solve6.py (fixed) on the 2,681 patterns with an identically zero minor
  recount.jsonl.gz                recount.py over the merged solutions
  six-points-curves.jsonl.gz      curves6.py on the positive-dimensional patterns (sorted values)
  curves-zero-minors.jsonl.gz     curves6.py on the positive-dimensional patterns among the 2,681
  hard.jsonl.gz                   curves7.py on the patterns where solve6.py or curves6.py ran out of time or memory
  rigid7.jsonl.gz                 rigid7.py: the rigid points of the other positive-dimensional patterns, values in class order
output: result.json (counts) and rigid6_7.txt.gz: one rigid set per line, up to similarity: its pattern (as in
  solve6.py), the seven squared distances divided by the largest (increasing), and, where needed to tell sets apart
  ('-' otherwise), the edge labelling by value rank (15 digits 0..6, least under relabelling the points)."""
import gzip, json, sys, os, itertools, collections
import numpy as np
DIR = sys.argv[1] if len(sys.argv) > 1 else '.'
def rd(f): return [json.loads(l) for l in gzip.open(os.path.join(DIR, f), 'rt')]
E6 = list(itertools.combinations(range(6), 2)); EI = {e: k for k, e in enumerate(E6)}
VP = np.array([[EI[tuple(sorted((s[i], s[j])))] for i, j in E6] for s in itertools.permutations(range(6))])
PERM7 = np.array(list(itertools.permutations(range(7))))

def canon_ranks(e): return tuple(int(x) for x in min(map(tuple, np.asarray(e)[VP])))
def from_sorted(pat, cf):
    """all similarity classes of configurations with pattern pat whose sorted values are cf"""
    P = np.array([int(c) for c in pat]); X = np.array([float(x) for x in cf]); rk = PERM7[:, P]; d = X[rk]
    D = np.zeros((len(rk), 6, 6))
    for k, (i, j) in enumerate(E6): D[:, i, j] = D[:, j, i] = d[:, k]
    ev = np.linalg.eigvalsh((D[:, 0, 1:, None] + D[:, 0, None, 1:] - D[:, 1:, 1:]) / 2)
    return {(canon_ranks(rk[a]), tuple(cf)) for a in np.nonzero((ev[:, 0] > -1e-9) & (ev[:, 2] < 1e-9))[0]}
def from_classes(pat, cf):
    """the similarity class of the configuration with values cf[c] on class c"""
    v = [float(x) for x in cf]; order = sorted(range(7), key=lambda c: v[c]); rank = {c: i for i, c in enumerate(order)}
    return {(canon_ranks([rank[int(c)] for c in pat]), tuple(cf[c] for c in order))}

status = {}; rigid = set(); src = collections.Counter()
sol = {r[0]: r for r in rd('six-points-solutions.jsonl.gz')}
for r in rd('rerun-zero-minors.jsonl.gz'): sol[r[0]] = r
rec = {r[0]: r for r in rd('recount.jsonl.gz')}
for k, r in sol.items():
    status[k] = r[3]
    if r[3] != 'zerodim' or not r[5]: continue
    if len(rec[k]) > 4:    # several non-similar sets share their values: keep the value-rank labelling
        S = {(k, tuple(cf), ''.join(map(str, c))) for c, cf in rec[k][4]}
    else:                  # each reported value list is exactly one set
        S = {(k, tuple(cf), '-') for cf in r[5]}
    assert len(S) == rec[k][3]
    rigid |= S; src['zerodim'] += len(S)
curves = {}
for f in ('six-points-curves.jsonl.gz', 'curves-zero-minors.jsonl.gz'):
    for r in rd(f): curves[''.join(map(str, r['col']))] = (r, 'sorted')
for r in rd('hard.jsonl.gz'): curves[''.join(map(str, r['col']))] = (r, 'classes')
# the rigid points of the other positive-dimensional patterns with their values in class order (rigid7.py): rebuilding
# them from sorted values also accepted assignments that lie on a family (ChatGPT's audit, December 2026)
for r in rd('rigid7.jsonl.gz'):
    k = ''.join(map(str, r['col'])); assert r['status'] == 'ok' and curves[k][1] == 'sorted'
    curves[k] = (dict(curves[k][0], rigid=r['rigid']), 'classes')
assert not any(kind == 'sorted' and r.get('rigid') for r, kind in curves.values())
fam = collections.Counter(); famdim = collections.Counter(); open_ = []
for k, (r, kind) in curves.items():
    status[k] = 'posdim:' + r['status'][:20]
    if r['status'] != 'ok': open_.append(k); continue
    for cf in r.get('rigid', []):
        S = from_sorted(k, sorted(cf, key=float)) if kind == 'sorted' else from_classes(k, cf)
        S = {(k, tuple(v), ''.join(map(str, c))) for c, v in S}
        src['posdim'] += len(S - rigid); rigid |= S
    dims = sorted({c['dim'] for c in r['comps'] if c.get('real_psd')})
    if dims: fam['patterns with a family'] += 1; famdim[max(dims)] += 1
    if dims and r.get('rigid'): fam['patterns with curves and rigid sets'] += 1  # a real family, not only complex (ChatGPT's audit)
    for c in r['comps']:
        if isinstance(c.get('sing'), list) and c['sing']: fam['components with real singular points'] += 1
        if c.get('sing') == 'posdim': fam['components with a positive-dimensional singular locus'] += 1
still = [k for k, s in status.items() if s == 'timeout' and k not in curves]
res = {'patterns': len(status), 'status': dict(collections.Counter(s if s in ('empty', 'zerodim') else s.split(':')[0] + ':' + s.split(':')[1][:7] if ':' in s else s for s in status.values())),
       'rigid sets': len(rigid), 'rigid by source': dict(src), 'families': dict(fam), 'patterns by family dimension': dict(famdim),
       'unresolved patterns': sorted(set(open_) | set(still))}
json.dump(res, open('result.json', 'w'), indent=1); print(json.dumps(res, indent=1)[:2000])
with gzip.open('rigid6_7.txt.gz', 'wt') as fo:
    for k, cf, c in sorted(rigid): fo.write(k + ' ' + ' '.join(cf) + ' ' + c + '\n')
