"""Extend the rigid seven-point sets by four points (../thirteen/rigid.py with four points instead of six).
python3 rigid.py JOBS   writes rigid.jsonl; resumes."""
import sys, os, json, time, multiprocessing as mp
HERE = os.path.dirname(os.path.abspath(__file__)); T13 = os.path.join(os.path.dirname(HERE), 'thirteen'); sys.path.append(T13)
from core import *
import importlib.util
_s = importlib.util.spec_from_file_location('rigid13', T13 + '/rigid.py'); r13 = importlib.util.module_from_spec(_s); _s.loader.exec_module(r13)
NEED = 4


def one(a):
    i, pr = a; t = time.process_time(); sh = set(); H = []; c = 0; AUDIT_STATS.clear()
    for s in r13.sols(r13.L7[i], pr):
        a, h, n = extend(s, NEED); sh |= a; H += h; c += n
    return dict(i=i, d=max(r13.L7[i]) + 1, cores=c, shapes=[repr(x) for x in sh], hits=H, audit=dict(AUDIT_STATS), t=time.process_time() - t)


if __name__ == '__main__':
    S = json.load(open(T13 + '/solutions7.json')); t0 = time.time()
    done = {json.loads(l)['i'] for l in open('rigid.jsonl')} if os.path.exists('rigid.jsonl') else set()
    W = sorted(((int(i), v) for i, v in S.items() if int(i) not in done), key=lambda w: max(r13.L7[w[0]])); print('todo', len(W), flush=True)
    with mp.Pool(int(sys.argv[1])) as P, open('rigid.jsonl', 'a') as fh:
        for k, r in enumerate(P.imap_unordered(one, W)):
            fh.write(json.dumps(r) + '\n'); fh.flush()
            if k % 100 == 0: print(k, r['d'], round(time.time() - t0), flush=True)
    print('done', round(time.time() - t0))
