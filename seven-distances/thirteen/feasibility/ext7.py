"""Time the 13-point extension of rigid 7-point sets: fourteen.py's method with n = 7, plus the case |S| = 1.
usage: ext7.py sample SEED COUNT JOBS LIMIT_SECONDS OUT   (random patterns of L7)
       ext7.py low JOBS LIMIT OUT                         (all patterns with at most 4 distances)"""
import os, sys, json, time, random, signal, multiprocessing as mp
from itertools import combinations
R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path[:0] = [R, R + '/fifteen', R + '/fourteen']
import fewdist as fd, fifteen as ff, fourteen as fo


def candidates7(conf, b):
    """fourteen.candidates plus the case |S| = 1 (possible when 7 - 2b <= 1): at least 6 - b new values are
    taken twice, their bisectors coincide in a line L, and y is on L and on an old circle about u."""
    good, irr = _old(conf, b)
    P, n = conf.points, len(conf.points)
    if n - 2 * b > 1:
        return good, irr
    old = conf.distances()
    bis = {pq: ff._bisector(conf, P[pq[0]], P[pq[1]]) for pq in combinations(range(n), 2)}
    groups = {}
    for pq, (x, y, z) in bis.items():
        l = x if x != 0 else y
        groups.setdefault((x / l, y / l, z / l), []).append(pq)
    for L, G in groups.items():
        for i in range(n):
            if sum(i not in pq for pq in G) < 6 - b:
                continue
            u, (p, q) = P[i], G[0]
            e = (P[q][0] - P[p][0], P[q][1] - P[p][1])
            t = (bis[G[0]][2] / 2 - conf.dot(u, e)) / conf.dot(e, e)     # u + t e lies on L
            f = (u[0] + t * e[0], u[1] + t * e[1])
            assert conf.d2(f, P[p]) == conf.d2(f, P[q])
            nv = fo.normal(conf, e)
            for rho in old:
                c = (rho - conf.d2(f, u)) / conf.dot(nv, nv)
                if not isinstance(c, fd.Alg) and c < 0:
                    continue
                if c != 0:
                    irr.add((f, nv, c))
                elif f not in P:
                    new = {conf.d2(f, x) for x in P} - old
                    if len(new) <= b:
                        good[f] = frozenset(new)
    return good, irr


_old = fo.candidates
fo.candidates = candidates7


class Timeout(Exception):
    pass


def _alarm(*a):
    raise Timeout


def one(a):
    i, p, limit = a
    signal.signal(signal.SIGVTALRM, _alarm)
    r = dict(i=i, d=max(p) + 1, cores=0, shapes=[], hits=0, deg=[], t_ext=[])
    t = time.process_time()
    signal.setitimer(signal.ITIMER_VIRTUAL, limit)
    try:
        r['stage'] = 'solve'
        try:
            sols = fd.solve_lengths(p)
        except ValueError as e:
            r['flex'] = str(e)
            sols = []
        r['t_solve'] = time.process_time() - t
        r['stage'] = 'extend'
        for s in sols:
            t1 = time.process_time()
            if not s.embeddings:
                continue
            r['deg'].append(s.field.deg if s.field else 1)
            sh, h, c = fo.extend(s)
            r['cores'] += c
            r['hits'] += h
            r['shapes'] += [repr(x) for x in sh]
            r['t_ext'].append(time.process_time() - t1)
        r['stage'] = 'done'
    except Timeout:
        r['stage'] += ' TIMEOUT'
    except Exception as e:
        r['stage'] += ' ERROR ' + repr(e)[:200]
    signal.setitimer(signal.ITIMER_VIRTUAL, 0)
    r['t'] = time.process_time() - t
    return r


if __name__ == '__main__':
    L7 = fd.load_patterns(R + '/certificates/L7.json')
    if sys.argv[1] == 'sample':
        seed, cnt, jobs, limit = map(int, sys.argv[2:6]); out = sys.argv[6]
        idx = random.Random(seed).sample([i for i, p in enumerate(L7) if max(p) >= 4], cnt)
    else:
        jobs, limit = map(int, sys.argv[2:4]); out = sys.argv[4]
        idx = [i for i, p in enumerate(L7) if max(p) == 3]    # the two 3-distance cores: d3b.py
    with open(out, 'w') as fh, mp.Pool(jobs) as P:
        for r in P.imap_unordered(one, [(i, L7[i], limit) for i in idx]):
            fh.write(json.dumps(r) + '\n'); fh.flush()
            print(r['i'], 'd', r['d'], r['stage'], 'cores', r['cores'], 'deg', r['deg'], 'solve %.1f' % r.get('t_solve', -1),
                  'ext', [round(x, 1) for x in r['t_ext']], 'shapes', len(r['shapes']), 'hits', r['hits'], flush=True)
