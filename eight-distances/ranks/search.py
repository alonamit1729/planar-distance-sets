"""Runs ranks.cpp on every possible diameter graph that no four points (with cover4: no three points) cover.

Let X have N >= 14 points and at most eight distances, and suppose that every eleven points of X have eight distances (otherwise X is found by
../extensions/extend.py).  Then no N - 11 points meet all pairs at one distance.  The m points on diameters are in convex position,
and every two diameters meet; thrackles.py lists the graphs.  For each other rank the pairs among the m points cannot be covered
by fewer than (N - 10) - (N - m) = m - 10 points.  N does not enter, so one search serves every N; a graph with cover number tau
matters for N <= tau + 10.

python3 search.py PROCESSES m [m ...]      appends to ranks-m.jsonl (one line per graph, or per part of a graph); resumes
python3 search.py PROCESSES cover4 m ...   the graphs with cover number exactly 4, needed for N = 14; appends to ranks-m-cover4.jsonl
"""
import json, os, subprocess, sys
from collections import Counter
from multiprocessing.pool import ThreadPool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.dirname(HERE))
import thrackles
PARTS = {9: 64, 10: 64, 11: 16}; PARTS4 = {8: 64, 9: 16, 10: 16, 11: 4}


def run(task):
    """One process for a batch of graphs (K = 1) or for one part of one graph."""
    m, batch, K, part = task
    text = ''.join(f"{i} {len(g)} " + ' '.join(f'{a} {b}' for a, b in g) + '\n' for i, _, g in batch)
    out = subprocess.run([os.path.join(HERE, 'ranks'), str(m), str(max(0, m - 10)), os.path.join(HERE, 'gram.txt'), str(K), str(part)],
                         input=text, capture_output=True, text=True, check=True).stdout.splitlines()
    rec, leaves = [], []; todo = {i: (tau, g) for i, tau, g in batch}
    for l in map(str.split, out):
        if l[0] == 'L':
            leaves.append((int(l[1]), ''.join(l[2:]))); continue
        i = int(l[1]); tau, g = todo.pop(i); stats = {l[k]: float(l[k + 1]) if l[k] == 'sec' else int(l[k + 1]) for k in range(2, len(l), 2)}
        assert stats['leaves'] == len(leaves) and all(j == i for j, _ in leaves)
        rec.append(dict(graph=i, tau=tau, edges=g, parts=K, part=part, **stats, patterns=[p for _, p in leaves])); leaves = []
    assert not todo and not leaves
    return rec


if __name__ == '__main__':
    if not os.path.exists(os.path.join(HERE, 'gram.txt')):
        subprocess.run([sys.executable, os.path.join(HERE, 'gramtable.py')], stdout=open(os.path.join(HERE, 'gram.txt'), 'w'), check=True)
    subprocess.run(['g++', '-O3', '-march=native', '-std=c++20', '-o', os.path.join(HERE, 'ranks'), os.path.join(HERE, 'ranks.cpp'), '-lflint'], check=True)
    four = sys.argv[2] == 'cover4'
    for m in map(int, sys.argv[3 if four else 2:]):
        _, found = thrackles.enumerate_graphs(m, 4 if four else 5); path = os.path.join(HERE, f'ranks-{m}-cover4.jsonl' if four else f'ranks-{m}.jsonl')
        if four: found = [g for g in found if thrackles.min_cover(g, m) == 4]
        graphs = sorted([(i, thrackles.min_cover(g, m), g) for i, g in enumerate(sorted(found))], key=lambda x: -x[1])
        done = {(r['graph'], r['part']) for r in map(json.loads, open(path))} if os.path.exists(path) else set()
        K = (PARTS4 if four else PARTS).get(m, 1); L = [[g for g in graphs if (g[0], p) not in done] for p in range(K)]; size = 1 if K > 1 or m < 9 else 50 if m > 12 else 5
        W = [(m, l[j:j + size], K, p) for p, l in enumerate(L) for j in range(0, len(l), size)]
        print(f'm = {m}: graphs by cover number', dict(sorted(Counter(t for _, t, _ in graphs).items())), 'tasks', len(W), flush=True)
        with ThreadPool(int(sys.argv[1])) as pool, open(path, 'a') as fh:
            for rec in pool.imap_unordered(run, W):
                fh.write(''.join(json.dumps(r) + '\n' for r in rec)); fh.flush()
        rec = [json.loads(l) for l in open(path)]
        assert {(r['graph'], r['part']) for r in rec} == {(i, p) for i, _, _ in graphs for p in range(K)} and len(rec) == K * len(graphs)
        print(f"m = {m}: nodes {sum(r['nodes'] for r in rec)}, certificates {sum(r['certificates'] for r in rec)}, rejected {sum(r['rejected'] for r in rec)}, "
              f"leaves by cover number {dict(Counter(r['tau'] for r in rec for _ in r['patterns']))}, {sum(r['sec'] for r in rec) / 3600:.2f} core hours", flush=True)
